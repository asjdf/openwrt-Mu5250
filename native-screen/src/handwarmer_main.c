/* SPDX-License-Identifier: GPL-3.0-or-later */
/* u60-handwarmer: Low-priority (SCHED_IDLE) closed-loop CPU hand warmer */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <errno.h>
#include <math.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

#if defined(__ARM_NEON) || defined(__aarch64__)
#include <arm_neon.h>
#define HAVE_ARM_NEON 1
#else
#define HAVE_ARM_NEON 0
#endif

#ifndef SCHED_IDLE
#define SCHED_IDLE 5
#endif

#define CONF_PATH "/etc/u60-warmer.conf"
#define PID_PATH  "/tmp/u60-handwarmer.pid"
#define OUT_PATH  "/tmp/u60-scr-warmer.json"
#define WL_LOCK   "/sys/power/wake_lock"
#define WL_UNLOCK "/sys/power/wake_unlock"
#define WL_NAME   "u60_handwarmer\n"
#define N_WORKERS 4
#define NEON_FLOATS 4096

static volatile sig_atomic_t g_stop = 0;
static volatile sig_atomic_t g_reload = 0;
static volatile sig_atomic_t g_duty_milli = 0;   /* 0..1000 */
static volatile sig_atomic_t g_active_cores = 4; /* 1..4 */
static volatile sig_atomic_t g_workload = 1;     /* 0=eco, 1=balanced, 2=neon */
static volatile sig_atomic_t g_sched_idle_ok = 0;
static volatile double g_sink = 0.0;

/* Static BSS scratch (16 KB/worker) stays in Cortex-A55 L1d/L2 with zero DRAM contention */
static float g_neon_buf[N_WORKERS][NEON_FLOATS] __attribute__((aligned(64)));

typedef struct {
    int    mode;          /* 0=power, 1=temp */
    double target_w;      /* 3.0..8.0 */
    int    target_temp_c; /* 32..42, always <= max_bat_c - 1 */
    int    dur_min;       /* 0|15|30|60 */
    int    cores;         /* 1..4 */
    int    workload;      /* 0=eco, 1=balanced, 2=neon */
    int    max_bat_c;     /* 38..44 (strict safety ceiling <= 44) */
    int    max_cpu_c;     /* 60..82 */
    int    min_bat_pct;   /* 10..80 */
    int    usb_only;      /* 0|1 */
    int    keep_awake;    /* 0|1 */
} warmer_cfg_t;

static void on_stop(int sig)
{
    (void)sig;
    g_stop = 1;
}

static void on_hup(int sig)
{
    (void)sig;
    g_reload = 1;
}

static uint64_t mono_us(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000ULL + (uint64_t)(ts.tv_nsec / 1000L);
}

static long read_sysfs_long(const char *path, long def)
{
    FILE *fp = fopen(path, "r");
    if (!fp) return def;
    char buf[64];
    long val = def;
    if (fgets(buf, sizeof(buf), fp)) {
        char *e = NULL;
        long parsed = strtol(buf, &e, 10);
        if (e != buf) val = parsed;
    }
    fclose(fp);
    return val;
}

static void write_str(const char *path, const char *s)
{
    FILE *fp = fopen(path, "w");
    if (!fp) return;
    fputs(s, fp);
    fclose(fp);
}

static double clamp_d(double v, double lo, double hi)
{
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static int clamp_i(int v, int lo, int hi)
{
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static void rstrip(char *s)
{
    size_t n = strlen(s);
    while (n > 0 && (s[n - 1] == '\n' || s[n - 1] == '\r' || s[n - 1] == ' ' || s[n - 1] == '\t')) {
        s[--n] = '\0';
    }
}

static const char *mode_name(int mode)
{
    return (mode == 1) ? "temp" : "power";
}

static const char *workload_name(int wl)
{
    if (wl == 0) return "eco";
    if (wl == 2) return "neon";
    return "balanced";
}

static void cfg_defaults(warmer_cfg_t *c)
{
    c->mode = 0;
    c->target_w = 4.5;
    c->target_temp_c = 38;
    c->dur_min = 30;
    c->cores = 4;
    c->workload = 1;
    c->max_bat_c = 42;
    c->max_cpu_c = 78;
    c->min_bat_pct = 20;
    c->usb_only = 0;
    c->keep_awake = 1;
}

static void cfg_clamp(warmer_cfg_t *c)
{
    c->mode = (c->mode == 1) ? 1 : 0;
    c->target_w = clamp_d(c->target_w, 3.0, 8.0);
    if (c->dur_min != 0 && c->dur_min != 15 && c->dur_min != 30 && c->dur_min != 60)
        c->dur_min = 30;
    c->cores = clamp_i(c->cores, 1, N_WORKERS);
    c->workload = clamp_i(c->workload, 0, 2);
    c->max_bat_c = clamp_i(c->max_bat_c, 38, 44);
    c->max_cpu_c = clamp_i(c->max_cpu_c, 60, 82);
    c->min_bat_pct = clamp_i(c->min_bat_pct, 10, 80);
    c->usb_only = c->usb_only ? 1 : 0;
    c->keep_awake = c->keep_awake ? 1 : 0;
    int t_cap = c->max_bat_c - 1;
    if (t_cap > 42) t_cap = 42;
    if (t_cap < 32) t_cap = 32;
    c->target_temp_c = clamp_i(c->target_temp_c, 32, t_cap);
}

static void read_conf(warmer_cfg_t *c)
{
    FILE *fp = fopen(CONF_PATH, "r");
    if (!fp) {
        cfg_clamp(c);
        return;
    }
    char line[128];
    while (fgets(line, sizeof(line), fp)) {
        rstrip(line);
        if (!strncmp(line, "MODE=", 5)) {
            if (!strcmp(line + 5, "temp")) c->mode = 1;
            else if (!strcmp(line + 5, "power")) c->mode = 0;
        } else if (!strncmp(line, "TARGET_W=", 9)) {
            double v = atof(line + 9);
            if (v >= 2.0 && v <= 10.0) c->target_w = v;
        } else if (!strncmp(line, "TARGET_TEMP_C=", 14)) {
            int v = atoi(line + 14);
            if (v >= 25 && v <= 45) c->target_temp_c = v;
        } else if (!strncmp(line, "DUR_MIN=", 8)) {
            int d = atoi(line + 8);
            if (d == 0 || d == 15 || d == 30 || d == 60) c->dur_min = d;
        } else if (!strncmp(line, "CORES=", 6)) {
            c->cores = atoi(line + 6);
        } else if (!strncmp(line, "WORKLOAD=", 9)) {
            if (!strcmp(line + 9, "eco")) c->workload = 0;
            else if (!strcmp(line + 9, "neon")) c->workload = 2;
            else if (!strcmp(line + 9, "balanced")) c->workload = 1;
        } else if (!strncmp(line, "MAX_BAT_C=", 10)) {
            c->max_bat_c = atoi(line + 10);
        } else if (!strncmp(line, "MAX_CPU_C=", 10)) {
            c->max_cpu_c = atoi(line + 10);
        } else if (!strncmp(line, "MIN_BAT_PCT=", 12)) {
            c->min_bat_pct = atoi(line + 12);
        } else if (!strncmp(line, "USB_ONLY=", 9)) {
            c->usb_only = atoi(line + 9);
        } else if (!strncmp(line, "KEEP_AWAKE=", 11)) {
            c->keep_awake = atoi(line + 11);
        }
    }
    fclose(fp);
    cfg_clamp(c);
}

typedef struct {
    double self_w;
    double cpu_c;
    double bat_c;
    int    bat_pct;
    int    usb_online;
    int    otg_out;
} sensor_t;

static void read_sensors(sensor_t *sn)
{
    long bat_uv = read_sysfs_long("/sys/class/power_supply/battery/voltage_now", 4000000);
    long bat_ua = read_sysfs_long("/sys/class/power_supply/battery/current_now", 0);
    double bat_v_mv = (double)bat_uv / 1000.0;
    double bat_i_ma = (double)bat_ua / 1000.0;
    double bat_w = fabs(bat_v_mv * bat_i_ma) / 1000000.0;

    long usb_on_raw = read_sysfs_long("/sys/class/power_supply/usb/online", 0);
    long usb_uv = read_sysfs_long("/sys/class/power_supply/usb/voltage_now", 0);
    long usb_ua = read_sysfs_long("/sys/class/power_supply/usb/current_now", 0);
    double usb_v_mv = (double)usb_uv / 1000.0;
    double usb_i_ma = fabs((double)usb_ua / 1000.0);
    double usb_w = (usb_v_mv * usb_i_ma) / 1000000.0;

    int usb_online = (usb_on_raw > 0) || (usb_v_mv >= 4000.0);
    int otg_out = (bat_i_ma < -100.0 && usb_v_mv >= 4000.0 && usb_i_ma >= 50.0);

    double self_w;
    if (otg_out) {
        self_w = bat_w - (usb_w / 0.90);
        if (self_w < 0.5) self_w = 0.5;
    } else if (usb_online && bat_i_ma > 80.0) {
        self_w = usb_w - (bat_w / 0.90);
        if (self_w < 0.5) self_w = 0.5;
    } else if (usb_online) {
        self_w = (usb_w > 0.3) ? usb_w : bat_w;
    } else {
        self_w = bat_w;
    }

    long bat_t = read_sysfs_long("/sys/class/power_supply/battery/temp", 250);
    long max_cpu_mt = 0;
    static const char *const tz_paths[4] = {
        "/sys/class/thermal/thermal_zone16/temp",
        "/sys/class/thermal/thermal_zone17/temp",
        "/sys/class/thermal/thermal_zone18/temp",
        "/sys/class/thermal/thermal_zone19/temp",
    };
    for (int i = 0; i < 4; i++) {
        long t = read_sysfs_long(tz_paths[i], 0);
        if (t > max_cpu_mt) max_cpu_mt = t;
    }
    if (max_cpu_mt <= 0) max_cpu_mt = 30000;

    sn->self_w = self_w;
    sn->bat_c = (double)bat_t / 10.0;
    sn->cpu_c = (double)max_cpu_mt / 1000.0;
    sn->bat_pct = (int)read_sysfs_long("/sys/class/power_supply/battery/capacity", 100);
    sn->usb_online = usb_online;
    sn->otg_out = otg_out;
}

static void write_status(int running, const warmer_cfg_t *c, double actual_w, int duty_pct,
                         int cpu_c, int bat_c, int rem_sec, int throttled, int sched_idle,
                         const char *reason)
{
    char tmp[96];
    snprintf(tmp, sizeof(tmp), "%s.tmp.%d", OUT_PATH, (int)getpid());
    FILE *fp = fopen(tmp, "w");
    if (!fp) return;
    fprintf(fp,
            "{\"running\":%d,\"mode\":\"%s\",\"target_w\":%.2f,\"target_temp_c\":%d,"
            "\"actual_w\":%.2f,\"duty_pct\":%d,\"cpu_c\":%d,\"bat_c\":%d,"
            "\"rem_sec\":%d,\"dur_min\":%d,\"cores\":%d,\"workload\":\"%s\","
            "\"max_bat_c\":%d,\"max_cpu_c\":%d,\"min_bat_pct\":%d,"
            "\"usb_only\":%d,\"keep_awake\":%d,\"throttled\":%d,\"sched_idle\":%d,"
            "\"reason\":\"%s\",\"ts\":%ld}\n",
            running, mode_name(c->mode), c->target_w, c->target_temp_c,
            actual_w, duty_pct, cpu_c, bat_c,
            rem_sec, c->dur_min, c->cores, workload_name(c->workload),
            c->max_bat_c, c->max_cpu_c, c->min_bat_pct,
            c->usb_only, c->keep_awake, throttled, sched_idle,
            reason ? reason : "", (long)time(NULL));
    fclose(fp);
    rename(tmp, OUT_PATH);
}

static void *worker_fn(void *arg)
{
    int id = (int)(uintptr_t)arg;
    /* Bypass musl's ENOSYS stub for sched_setscheduler by invoking kernel syscall directly */
    struct sched_param sp;
    memset(&sp, 0, sizeof(sp));
    setpriority(PRIO_PROCESS, 0, 19);
    if (syscall(SYS_sched_setscheduler, 0, SCHED_IDLE, &sp) == 0) {
        long pol = syscall(SYS_sched_getscheduler, 0);
        if (pol == SCHED_IDLE) g_sched_idle_ok = 1;
    }

    float *buf = g_neon_buf[id];
    for (int i = 0; i < NEON_FLOATS; i++) {
        buf[i] = 0.00008f + (float)((i + id * 17) % 64) * 0.0000006f;
    }

    double a = 1.000123 + (double)id * 0.0017;
    double b = 0.999731 + (double)id * 0.0023;
    double c = 1.41421356;
    uint64_t x = 0x9e3779b97f4a7c15ULL ^ (uint64_t)(id + 1);
    uint64_t y = 0xd1b54a32d192ed03ULL ^ ((uint64_t)(id + 1) * 0x9e3779b9ULL);
    int idx = (id * 256) & (NEON_FLOATS - 1);

#if HAVE_ARM_NEON
    float32x4_t v0 = vdupq_n_f32(1.01f + (float)id * 0.03f);
    float32x4_t v1 = vdupq_n_f32(1.07f + (float)id * 0.02f);
    float32x4_t v2 = vdupq_n_f32(0.97f + (float)id * 0.04f);
    float32x4_t v3 = vdupq_n_f32(1.13f + (float)id * 0.01f);
    const float32x4_t vc0 = vdupq_n_f32(0.99990f);
    const float32x4_t vc1 = vdupq_n_f32(0.99989f);
    const float32x4_t vc2 = vdupq_n_f32(0.99991f);
    const float32x4_t vc3 = vdupq_n_f32(0.99988f);
    const float32x4_t v_base = vdupq_n_f32(0.00008f);
    const float32x4_t v_scale = vdupq_n_f32(0.00002f);
#endif

    while (!g_stop) {
        int dm = g_duty_milli;
        if (id >= g_active_cores || dm < 10) {
            usleep(100000);
            continue;
        }
        int wl = g_workload;
        uint64_t period_us = 50000ULL;
        uint64_t on_us = (uint64_t)dm * period_us / 1000ULL;
        uint64_t t0 = mono_us();

        if (wl == 0) {
            /* eco: lightweight integer ALU mix */
            while (!g_stop && (mono_us() - t0) < on_us) {
                for (int k = 0; k < 256; k++) {
                    x ^= x << 13;
                    x ^= x >> 7;
                    x ^= x << 17;
                    y = y * 6364136223846793005ULL + (x | 1ULL);
                }
            }
            g_sink = (double)((x ^ y) & 0xffULL);
        } else if (wl == 2) {
#if HAVE_ARM_NEON
            /* neon: 4-accumulator 128-bit SIMD vfmaq_f32 + 16KB L1/L2 stride + int ALU */
            while (!g_stop && (mono_us() - t0) < on_us) {
                for (int k = 0; k < 64; k++) {
                    float32x4_t m0 = vld1q_f32(&buf[idx]);
                    float32x4_t m1 = vld1q_f32(&buf[idx + 4]);
                    float32x4_t m2 = vld1q_f32(&buf[idx + 8]);
                    float32x4_t m3 = vld1q_f32(&buf[idx + 12]);
                    for (int r = 0; r < 8; r++) {
                        v0 = vfmaq_f32(m0, v0, vc0);
                        v1 = vfmaq_f32(m1, v1, vc1);
                        v2 = vfmaq_f32(m2, v2, vc2);
                        v3 = vfmaq_f32(m3, v3, vc3);
                    }
                    vst1q_f32(&buf[idx],      vfmaq_f32(v_base, v0, v_scale));
                    vst1q_f32(&buf[idx + 4],  vfmaq_f32(v_base, v1, v_scale));
                    vst1q_f32(&buf[idx + 8],  vfmaq_f32(v_base, v2, v_scale));
                    vst1q_f32(&buf[idx + 12], vfmaq_f32(v_base, v3, v_scale));
                    idx = (idx + 16) & (NEON_FLOATS - 1);
                    x ^= x << 13;
                    x ^= x >> 7;
                    x ^= x << 17;
                    y = y * 2862933555777941757ULL + x;
                }
            }
            float32x4_t svec = vaddq_f32(vaddq_f32(v0, v1), vaddq_f32(v2, v3));
            g_sink = (double)vgetq_lane_f32(svec, 0) + (double)(y & 0xffULL);
#else
            while (!g_stop && (mono_us() - t0) < on_us) {
                for (int k = 0; k < 256; k++) {
                    a = a * c + b;
                    b = b * 0.999991 + a * 0.000009;
                    c = c + 0.0000001;
                    if (a > 1e9) { a *= 1e-9; b *= 1e-9; }
                    if (c > 2.0) c = 1.41421356;
                    x ^= x << 13;
                    x ^= x >> 7;
                    x ^= x << 17;
                }
            }
            g_sink = a + b + c + (double)(x & 0xffULL);
#endif
        } else {
            /* balanced: FP64 FMA + integer ALU */
            while (!g_stop && (mono_us() - t0) < on_us) {
                for (int k = 0; k < 256; k++) {
                    a = a * c + b;
                    b = b * 0.999991 + a * 0.000009;
                    c = c + 0.0000001;
                    if (a > 1e9) { a *= 1e-9; b *= 1e-9; }
                    if (c > 2.0) c = 1.41421356;
                    x ^= x << 13;
                    x ^= x >> 7;
                    x ^= x << 17;
                }
            }
            g_sink = a + b + c + (double)(x & 0xffULL);
        }

        uint64_t spent = mono_us() - t0;
        if (!g_stop && spent < period_us) {
            usleep((useconds_t)(period_us - spent));
        }
    }
    return NULL;
}

int main(int argc, char **argv)
{
    warmer_cfg_t cfg;
    cfg_defaults(&cfg);
    read_conf(&cfg);
    if (argc >= 2) {
        double v = atof(argv[1]);
        if (v >= 2.0 && v <= 10.0) cfg.target_w = v;
    }
    if (argc >= 3) {
        int d = atoi(argv[2]);
        if (d == 0 || d == 15 || d == 30 || d == 60) cfg.dur_min = d;
    }
    cfg_clamp(&cfg);

    for (int fd = 3; fd < 64; fd++) close(fd);
    signal(SIGTERM, on_stop);
    signal(SIGINT, on_stop);
    signal(SIGHUP, on_hup);

    FILE *pf = fopen(PID_PATH, "w");
    if (pf) {
        fprintf(pf, "%d\n", (int)getpid());
        fclose(pf);
    }

    int wl_held = 0;
    if (cfg.keep_awake) {
        write_str(WL_LOCK, WL_NAME);
        wl_held = 1;
    }

    g_active_cores = cfg.cores;
    g_workload = cfg.workload;

    pthread_t th[N_WORKERS];
    int started = 0;
    for (int i = 0; i < N_WORKERS; i++) {
        if (pthread_create(&th[i], NULL, worker_fn, (void *)(uintptr_t)i) == 0)
            started++;
    }
    usleep(50000);

    sensor_t sn;
    read_sensors(&sn);
    double ema_w = sn.self_w;
    double ema_bat = sn.bat_c;
    double duty = 0.25;
    g_duty_milli = (int)(duty * 1000.0);

    uint64_t start_us = mono_us();
    uint64_t last_emit_us = 0;
    const char *stop_reason = "";

    while (!g_stop) {
        if (g_reload) {
            g_reload = 0;
            int prev_dur = cfg.dur_min;
            read_conf(&cfg);
            if (cfg.dur_min != prev_dur) start_us = mono_us();
            g_active_cores = cfg.cores;
            g_workload = cfg.workload;
            if (cfg.keep_awake && !wl_held) {
                write_str(WL_LOCK, WL_NAME);
                wl_held = 1;
            } else if (!cfg.keep_awake && wl_held) {
                write_str(WL_UNLOCK, WL_NAME);
                wl_held = 0;
            }
            last_emit_us = 0;
        }

        read_sensors(&sn);
        ema_w = 0.45 * sn.self_w + 0.55 * ema_w;
        ema_bat = 0.35 * sn.bat_c + 0.65 * ema_bat;

        /* Elapsed & timer check */
        int elapsed_s = (int)((mono_us() - start_us) / 1000000ULL);
        int rem_sec = (cfg.dur_min > 0) ? (cfg.dur_min * 60 - elapsed_s) : 0;
        if (cfg.dur_min > 0 && rem_sec <= 0) {
            rem_sec = 0;
            stop_reason = "定时结束";
            break;
        }

        /* Hard safety interlocks */
        if (cfg.usb_only && (!sn.usb_online || sn.otg_out)) {
            stop_reason = "未插电保护";
            break;
        }
        if (sn.bat_c >= (double)cfg.max_bat_c || sn.cpu_c >= (double)cfg.max_cpu_c) {
            stop_reason = "温控保护";
            break;
        }
        if ((!sn.usb_online || sn.otg_out) && sn.bat_pct <= cfg.min_bat_pct) {
            stop_reason = "低电量保护";
            break;
        }

        /* Soft thermal derating cap */
        double max_duty = (cfg.workload == 0) ? 0.70 : 1.0;
        int throttled = 0;
        if (sn.bat_c >= (double)cfg.max_bat_c - 2.5) {
            double c_bat = ((double)cfg.max_bat_c - 0.5 - sn.bat_c) / 2.0;
            if (c_bat < 0.0) c_bat = 0.0;
            if (c_bat < max_duty) max_duty = c_bat;
            throttled = 1;
        }
        if (sn.cpu_c >= (double)cfg.max_cpu_c - 6.0) {
            double c_cpu = ((double)cfg.max_cpu_c - 1.0 - sn.cpu_c) / 5.0;
            if (c_cpu < 0.0) c_cpu = 0.0;
            if (c_cpu < max_duty) max_duty = c_cpu;
            throttled = 1;
        }

        /* Dual closed-loop controller */
        if (cfg.mode == 1) {
            double eff_t = fmin((double)cfg.target_temp_c, (double)cfg.max_bat_c - 1.0);
            double err_t = eff_t - ema_bat;
            if (err_t >= 2.0) {
                duty = clamp_d(duty + 0.08, 0.0, max_duty);
            } else if (err_t <= -0.3) {
                duty = clamp_d(duty - 0.10, 0.0, max_duty);
            } else {
                double want = clamp_d(err_t * 0.45, 0.0, max_duty);
                double delta = clamp_d(want - duty, -0.06, 0.06);
                duty = clamp_d(duty + delta, 0.0, max_duty);
            }
        } else {
            double err = cfg.target_w - ema_w;
            double delta = clamp_d(0.08 * err, -0.10, 0.10);
            duty = clamp_d(duty + delta, 0.0, max_duty);
        }
        g_duty_milli = (int)(duty * 1000.0 + 0.5);

        uint64_t now_us = mono_us();
        if (last_emit_us == 0 || (now_us - last_emit_us) >= 1000000ULL) {
            last_emit_us = now_us;
            write_status(1, &cfg, ema_w, (int)(duty * 100.0 + 0.5),
                         (int)(sn.cpu_c + 0.5), (int)(sn.bat_c + 0.5),
                         rem_sec, throttled, (int)g_sched_idle_ok, "");
        }

        usleep(500000);
    }

    g_stop = 1;
    g_duty_milli = 0;
    for (int i = 0; i < started; i++)
        pthread_join(th[i], NULL);

    read_sensors(&sn);
    write_status(0, &cfg, sn.self_w, 0,
                 (int)(sn.cpu_c + 0.5), (int)(sn.bat_c + 0.5),
                 0, 0, (int)g_sched_idle_ok, stop_reason);
    write_str(WL_UNLOCK, WL_NAME);
    unlink(PID_PATH);
    return 0;
}
