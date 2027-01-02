/* SPDX-License-Identifier: GPL-3.0-or-later */
/* u60-handwarmer: Low-priority (SCHED_IDLE) closed-loop ARMv8.2 + LPDDR5 CPU hand warmer */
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
#include <sys/mman.h>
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

#define CONF_PATH   "/etc/u60-warmer.conf"
#define PID_PATH    "/tmp/u60-handwarmer.pid"
#define OUT_PATH    "/tmp/u60-scr-warmer.json"
#define WL_LOCK     "/sys/power/wake_lock"
#define WL_UNLOCK   "/sys/power/wake_unlock"
#define WL_NAME     "u60_handwarmer\n"
#define N_WORKERS   4
#define TURBO_BYTES (16 * 1024 * 1024)

static volatile sig_atomic_t g_stop = 0;
static volatile sig_atomic_t g_reload = 0;
static volatile sig_atomic_t g_duty_milli = 0;   /* 0..1000 */
static volatile sig_atomic_t g_active_cores = 4; /* 1..4 */
static volatile sig_atomic_t g_workload = 2;     /* 0=eco, 1=balanced, 2=neon, 3=turbo */
static volatile sig_atomic_t g_sched_idle_ok = 0;
static volatile double g_sink = 0.0;

typedef struct {
    int    mode;          /* 0=power, 1=temp */
    double target_w;      /* 3.0..10.0 */
    int    target_temp_c; /* 32..42, always <= max_bat_c - 1 */
    int    dur_min;       /* 0|15|30|60 */
    int    cores;         /* 1..4 */
    int    workload;      /* 0=eco, 1=balanced, 2=neon, 3=turbo */
    int    max_bat_c;     /* 38..44 (strict safety ceiling <= 44) */
    int    max_cpu_c;     /* 65..90 */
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
    if (wl == 1) return "balanced";
    if (wl == 3) return "turbo";
    return "neon";
}

static void cfg_defaults(warmer_cfg_t *c)
{
    c->mode = 0;
    c->target_w = 5.5;
    c->target_temp_c = 38;
    c->dur_min = 30;
    c->cores = 4;
    c->workload = 2;
    c->max_bat_c = 42;
    c->max_cpu_c = 85;
    c->min_bat_pct = 20;
    c->usb_only = 0;
    c->keep_awake = 1;
}

static void cfg_clamp(warmer_cfg_t *c)
{
    c->mode = (c->mode == 1) ? 1 : 0;
    c->target_w = clamp_d(c->target_w, 3.0, 10.0);
    if (c->dur_min != 0 && c->dur_min != 15 && c->dur_min != 30 && c->dur_min != 60)
        c->dur_min = 30;
    c->cores = clamp_i(c->cores, 1, N_WORKERS);
    c->workload = clamp_i(c->workload, 0, 3);
    c->max_bat_c = clamp_i(c->max_bat_c, 38, 44);
    c->max_cpu_c = clamp_i(c->max_cpu_c, 65, 90);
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
            if (v >= 2.0 && v <= 12.0) c->target_w = v;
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
            else if (!strcmp(line + 9, "balanced")) c->workload = 1;
            else if (!strcmp(line + 9, "neon")) c->workload = 2;
            else if (!strcmp(line + 9, "turbo")) c->workload = 3;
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

    /* Pin worker 1-per-core and set true kernel SCHED_IDLE (bypassing musl stub) */
    cpu_set_t cs;
    CPU_ZERO(&cs);
    CPU_SET(id % N_WORKERS, &cs);
    (void)sched_setaffinity(0, sizeof(cs), &cs);

    struct sched_param sp;
    memset(&sp, 0, sizeof(sp));
    setpriority(PRIO_PROCESS, 0, 19);
    if (syscall(SYS_sched_setscheduler, 0, SCHED_IDLE, &sp) == 0) {
        long pol = syscall(SYS_sched_getscheduler, 0);
        if (pol == SCHED_IDLE) g_sched_idle_ok = 1;
    }

    uint64_t x = 0x5555555555555555ULL ^ ((uint64_t)(id + 1) * 0x9e3779b97f4a7c15ULL);
    uint64_t y = 0xAAAAAAAAAAAAAAAAULL ^ ((uint64_t)(id + 1) * 0xd1b54a32d192ed03ULL);
    double ba = 1.07 + (double)id * 0.11, bb = -1.23 - (double)id * 0.09;
    double bbias = 1.41421356;

#if HAVE_ARM_NEON
    int8x16_t a0 = vdupq_n_s8(0x55), b0 = vdupq_n_s8((int8_t)0xAA);
    int8x16_t a1 = vdupq_n_s8(0x33), b1 = vdupq_n_s8((int8_t)0xCC);
    int8x16_t a2 = vdupq_n_s8(0x69), b2 = vdupq_n_s8((int8_t)0x96);
    int8x16_t a3 = vdupq_n_s8(0x0F), b3 = vdupq_n_s8((int8_t)0xF0);
    const int8x16_t inv8 = vdupq_n_s8((int8_t)0xFF);
    int32x4_t d0 = vdupq_n_s32(0x13572468), d1 = vdupq_n_s32((int32_t)0xACE12468);
    int32x4_t d2 = vdupq_n_s32(0x24681357), d3 = vdupq_n_s32((int32_t)0xF0E1D2C3);
    uint8x16_t e0 = vdupq_n_u8(0x5A), e1 = vdupq_n_u8(0xA5);
    uint8x16_t e2 = vdupq_n_u8(0x3C), e3 = vdupq_n_u8(0xC3);
    uint8x16_t k0 = vdupq_n_u8(0x69), k1 = vdupq_n_u8(0x96);
    const float32x4_t v_m05 = vdupq_n_f32(-0.5f);
    float32x4_t fb0 = { -1.1f, 1.3f, -1.7f, 1.9f };
    float32x4_t fb1 = {  1.2f, -1.4f, 1.8f, -1.6f };
    float32x4_t f0  = {  0.7f, -0.9f, 1.2f, -1.4f };
    float32x4_t f1  = { -1.3f,  0.8f, -1.5f, 1.1f };
#ifdef __ARM_FEATURE_FP16_VECTOR_ARITHMETIC
    const float16x8_t hf_m05 = vdupq_n_f16(-0.5f);
    float16x8_t hfb = { -1.1f, 1.3f, -1.7f, 1.9f, -1.2f, 1.4f, -1.6f, 1.8f };
    float16x8_t hf0 = vdupq_n_f16(0.9f), hf1 = vdupq_n_f16(-1.1f);
#endif
    const uint64x2_t flip64 = vdupq_n_u64(0xFFFFFFFFFFFFFFFFULL);
#endif

    uint8_t *dbuf = NULL;
    size_t off = (size_t)id * 4096U;

    while (!g_stop) {
        int dm = g_duty_milli;
        int wl = g_workload;
        if (id >= g_active_cores || dm < 10) {
            if (dbuf) {
                munmap(dbuf, TURBO_BYTES);
                dbuf = NULL;
            }
            usleep(100000);
            continue;
        }

        if (wl == 3) {
            if (!dbuf) {
                uint8_t *m = mmap(NULL, TURBO_BYTES, PROT_READ | PROT_WRITE,
                                  MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
                if (m != MAP_FAILED) {
                    dbuf = m;
                    uint64_t *p = (uint64_t *)dbuf;
                    for (size_t j = 0; j < TURBO_BYTES / 8; j++) {
                        p[j] = (j & 1) ? 0xAAAAAAAAAAAAAAAAULL : 0x5555555555555555ULL;
                    }
                } else {
                    wl = 2;
                }
            }
        } else if (dbuf) {
            munmap(dbuf, TURBO_BYTES);
            dbuf = NULL;
        }

        /* At >=99% duty, run long uninterrupted 150ms bursts with zero usleep bubbles */
        uint64_t period_us = (dm >= 990) ? 150000ULL : 50000ULL;
        uint64_t on_us = (dm >= 990) ? period_us : ((uint64_t)dm * period_us / 1000ULL);
        uint64_t t0 = mono_us();

        if (wl == 0) {
            /* eco: lightweight integer ALU mix */
            while (!g_stop && (mono_us() - t0) < on_us) {
                for (int k = 0; k < 512; k++) {
                    x ^= x << 13;
                    x ^= x >> 7;
                    x ^= x << 17;
                    y = y * 6364136223846793005ULL + (x | 1ULL);
                }
            }
            g_sink = (double)((x ^ y) & 0xffULL);
        } else if (wl == 1) {
            /* balanced: non-converging sign-flipping FP64/NEON + int64 ALU (L1-resident) */
            while (!g_stop && (mono_us() - t0) < on_us) {
                for (int k = 0; k < 512; k++) {
                    ba = bbias - 0.5 * ba;
                    bb = -bbias - 0.5 * bb;
                    bbias = -bbias;
#if HAVE_ARM_NEON
                    f0 = vfmaq_f32(fb0, f0, v_m05);
                    f1 = vfmaq_f32(fb1, f1, v_m05);
                    fb0 = vnegq_f32(fb0);
                    fb1 = vnegq_f32(fb1);
#endif
                    x = x * 6364136223846793005ULL + y;
                    y ^= y << 13; y ^= y >> 7; y ^= y << 17;
                }
            }
#if HAVE_ARM_NEON
            g_sink = ba + bb + (double)vgetq_lane_f32(f0, 0) + (double)(x & 0xffULL);
#else
            g_sink = ba + bb + (double)(x & 0xffULL);
#endif
        } else if (wl == 2) {
            /* neon (强力): stall-free ARMv8.2 multi-unit sdot + aes + fp16 + fp32 + int64 (L1) */
            while (!g_stop && (mono_us() - t0) < on_us) {
#if HAVE_ARM_NEON
                for (int k = 0; k < 1024; k++) {
#ifdef __ARM_FEATURE_DOTPROD
                    d0 = vdotq_s32(d0, a0, b0);
                    d1 = vdotq_s32(d1, a1, b1);
                    d2 = vdotq_s32(d2, a2, b2);
                    d3 = vdotq_s32(d3, a3, b3);
                    a0 = veorq_s8(a0, inv8); a1 = veorq_s8(a1, inv8);
                    a2 = veorq_s8(a2, inv8); a3 = veorq_s8(a3, inv8);
#else
                    d0 = vmlal_s16(d0, vget_low_s16(vreinterpretq_s16_s8(a0)), vget_low_s16(vreinterpretq_s16_s8(b0)));
                    a0 = veorq_s8(a0, inv8);
#endif
#ifdef __ARM_FEATURE_CRYPTO
                    e0 = vaesmcq_u8(vaeseq_u8(e0, k0));
                    e1 = vaesmcq_u8(vaeseq_u8(e1, k1));
                    e2 = vaesmcq_u8(vaeseq_u8(e2, k0));
                    e3 = vaesmcq_u8(vaeseq_u8(e3, k1));
#else
                    e0 = veorq_u8(e0, k0); k0 = vaddq_u8(k0, e1);
#endif
                    f0 = vfmaq_f32(fb0, f0, v_m05);
                    f1 = vfmaq_f32(fb1, f1, v_m05);
                    fb0 = vnegq_f32(fb0); fb1 = vnegq_f32(fb1);
#ifdef __ARM_FEATURE_FP16_VECTOR_ARITHMETIC
                    hf0 = vfmaq_f16(hfb, hf0, hf_m05);
                    hf1 = vfmaq_f16(hfb, hf1, hf_m05);
                    hfb = vnegq_f16(hfb);
#endif
                    x = x * 6364136223846793005ULL + y;
                    y ^= y << 13; y ^= y >> 7; y ^= y << 17;
                }
#else
                for (int k = 0; k < 512; k++) {
                    ba = bbias - 0.5 * ba;
                    bb = -bbias - 0.5 * bb;
                    bbias = -bbias;
                    x = x * 6364136223846793005ULL + y;
                }
#endif
            }
#if HAVE_ARM_NEON
            g_sink = (double)(vgetq_lane_s32(d0, 0) ^ vgetq_lane_s32(d1, 0) ^
                              vgetq_lane_s32(d2, 0) ^ vgetq_lane_s32(d3, 0))
                   + (double)(vgetq_lane_u8(e0, 0) ^ vgetq_lane_u8(e1, 0) ^
                              vgetq_lane_u8(e2, 0) ^ vgetq_lane_u8(e3, 0))
                   + (double)vgetq_lane_f32(f0, 0) + (double)vgetq_lane_f32(f1, 0)
#ifdef __ARM_FEATURE_FP16_VECTOR_ARITHMETIC
                   + (double)vgetq_lane_f16(hf0, 0) + (double)vgetq_lane_f16(hf1, 0)
#endif
                   + (double)(x ^ y);
#else
            g_sink = ba + bb + (double)(x ^ y);
#endif
        } else {
            /* turbo (极热): K3b multi-unit ARMv8.2 + 16MB/core LPDDR5 bit-flip streaming */
            while (!g_stop && (mono_us() - t0) < on_us) {
#if HAVE_ARM_NEON
                for (int k = 0; k < 512; k++) {
                    uint64x2_t m0 = vld1q_u64((const uint64_t *)(dbuf + off));
                    uint64x2_t m1 = vld1q_u64((const uint64_t *)(dbuf + off + 16));
                    uint64x2_t m2 = vld1q_u64((const uint64_t *)(dbuf + off + 32));
                    uint64x2_t m3 = vld1q_u64((const uint64_t *)(dbuf + off + 48));
                    vst1q_u64((uint64_t *)(dbuf + off),      veorq_u64(m0, flip64));
                    vst1q_u64((uint64_t *)(dbuf + off + 16), veorq_u64(m1, vreinterpretq_u64_u8(e0)));
                    vst1q_u64((uint64_t *)(dbuf + off + 32), veorq_u64(m2, flip64));
                    vst1q_u64((uint64_t *)(dbuf + off + 48), veorq_u64(m3, vreinterpretq_u64_s32(d0)));
                    off = (off + 64) & (TURBO_BYTES - 1);
                    for (int r = 0; r < 6; r++) {
#ifdef __ARM_FEATURE_DOTPROD
                        d0 = vdotq_s32(d0, a0, b0);
                        d1 = vdotq_s32(d1, a1, b1);
                        d2 = vdotq_s32(d2, a2, b2);
                        d3 = vdotq_s32(d3, a3, b3);
                        a0 = veorq_s8(a0, inv8); a1 = veorq_s8(a1, inv8);
#endif
#ifdef __ARM_FEATURE_CRYPTO
                        e0 = vaesmcq_u8(vaeseq_u8(e0, k0));
                        e1 = vaesmcq_u8(vaeseq_u8(e1, k1));
#endif
                        f0 = vfmaq_f32(fb0, f0, v_m05);
                        f1 = vfmaq_f32(fb1, f1, v_m05);
                        fb0 = vnegq_f32(fb0); fb1 = vnegq_f32(fb1);
#ifdef __ARM_FEATURE_FP16_VECTOR_ARITHMETIC
                        hf0 = vfmaq_f16(hfb, hf0, hf_m05);
                        hfb = vnegq_f16(hfb);
#endif
                    }
                    x = x * 6364136223846793005ULL + y;
                    y ^= y << 13; y ^= y >> 7; y ^= y << 17;
                }
#else
                for (int k = 0; k < 512; k++) {
                    dbuf[off] ^= 0xFF;
                    off = (off + 64) & (TURBO_BYTES - 1);
                    ba = bbias - 0.5 * ba;
                    bbias = -bbias;
                }
#endif
            }
#if HAVE_ARM_NEON
            g_sink = (double)(vgetq_lane_s32(d0, 0) ^ vgetq_lane_s32(d1, 0))
                   + (double)(vgetq_lane_u8(e0, 0) ^ vgetq_lane_u8(e1, 0))
                   + (double)vgetq_lane_f32(f0, 0)
#ifdef __ARM_FEATURE_FP16_VECTOR_ARITHMETIC
                   + (double)vgetq_lane_f16(hf0, 0)
#endif
                   + (double)(x ^ y);
#else
            g_sink = ba + (double)(x ^ y);
#endif
        }

        if (dm < 990) {
            uint64_t spent = mono_us() - t0;
            if (!g_stop && spent < period_us) {
                usleep((useconds_t)(period_us - spent));
            }
        }
    }

    if (dbuf) {
        munmap(dbuf, TURBO_BYTES);
        dbuf = NULL;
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
        if (v >= 2.0 && v <= 12.0) cfg.target_w = v;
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
    double duty = 0.60;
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
        double max_duty = (cfg.workload == 0) ? 0.65 : 1.0;
        int throttled = 0;
        if (sn.bat_c >= (double)cfg.max_bat_c - 2.5) {
            double c_bat = ((double)cfg.max_bat_c - 0.5 - sn.bat_c) / 2.0;
            if (c_bat < 0.0) c_bat = 0.0;
            if (c_bat < max_duty) max_duty = c_bat;
            throttled = 1;
        }
        if (sn.cpu_c >= (double)cfg.max_cpu_c - 5.0) {
            double c_cpu = ((double)cfg.max_cpu_c - 1.0 - sn.cpu_c) / 4.0;
            if (c_cpu < 0.0) c_cpu = 0.0;
            if (c_cpu < max_duty) max_duty = c_cpu;
            throttled = 1;
        }

        /* Dual closed-loop controller (fast ramp: ±0.15/500ms) */
        if (cfg.mode == 1) {
            double eff_t = fmin((double)cfg.target_temp_c, (double)cfg.max_bat_c - 1.0);
            double err_t = eff_t - ema_bat;
            if (err_t >= 2.0) {
                duty = clamp_d(duty + 0.15, 0.0, max_duty);
            } else if (err_t <= -0.3) {
                duty = clamp_d(duty - 0.15, 0.0, max_duty);
            } else {
                double want = clamp_d(err_t * 0.45, 0.0, max_duty);
                double delta = clamp_d(want - duty, -0.08, 0.08);
                duty = clamp_d(duty + delta, 0.0, max_duty);
            }
        } else {
            double err = cfg.target_w - ema_w;
            double delta = clamp_d(0.10 * err, -0.15, 0.15);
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
