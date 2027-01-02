/* SPDX-License-Identifier: GPL-3.0-or-later */
/* u60-handwarmer: Low-priority (SCHED_IDLE) closed-loop power-controlled CPU hand warmer */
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

static volatile sig_atomic_t g_stop = 0;
static volatile sig_atomic_t g_reload = 0;
static volatile sig_atomic_t g_duty_milli = 0;   /* 0..1000 */
static volatile sig_atomic_t g_sched_idle_ok = 0;
static volatile double g_sink = 0.0;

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

static void read_conf(double *target_w, int *dur_min)
{
    FILE *fp = fopen(CONF_PATH, "r");
    if (!fp) return;
    char line[128];
    while (fgets(line, sizeof(line), fp)) {
        if (!strncmp(line, "TARGET_W=", 9)) {
            double v = atof(line + 9);
            if (v >= 2.0 && v <= 10.0) *target_w = clamp_d(v, 3.0, 8.0);
        } else if (!strncmp(line, "DUR_MIN=", 8)) {
            int d = atoi(line + 8);
            if (d == 0 || d == 15 || d == 30 || d == 60) *dur_min = d;
        }
    }
    fclose(fp);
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

static void write_status(int running, double target_w, double actual_w, int duty_pct,
                         int cpu_c, int bat_c, int rem_sec, int dur_min,
                         int throttled, int sched_idle, const char *reason)
{
    char tmp[96];
    snprintf(tmp, sizeof(tmp), "%s.tmp.%d", OUT_PATH, (int)getpid());
    FILE *fp = fopen(tmp, "w");
    if (!fp) return;
    fprintf(fp,
            "{\"running\":%d,\"target_w\":%.2f,\"actual_w\":%.2f,\"duty_pct\":%d,"
            "\"cpu_c\":%d,\"bat_c\":%d,\"rem_sec\":%d,\"dur_min\":%d,"
            "\"throttled\":%d,\"sched_idle\":%d,\"reason\":\"%s\",\"ts\":%ld}\n",
            running, target_w, actual_w, duty_pct,
            cpu_c, bat_c, rem_sec, dur_min,
            throttled, sched_idle, reason ? reason : "", (long)time(NULL));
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

    double a = 1.000123 + (double)id * 0.0017;
    double b = 0.999731 + (double)id * 0.0023;
    double c = 1.41421356;
    uint64_t x = 0x9e3779b97f4a7c15ULL ^ (uint64_t)(id + 1);

    while (!g_stop) {
        int dm = g_duty_milli;
        if (dm < 10) {
            usleep(100000);
            continue;
        }
        uint64_t period_us = 50000ULL;
        uint64_t on_us = (uint64_t)dm * period_us / 1000ULL;
        uint64_t t0 = mono_us();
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
        uint64_t spent = mono_us() - t0;
        if (!g_stop && spent < period_us) {
            usleep((useconds_t)(period_us - spent));
        }
    }
    return NULL;
}

int main(int argc, char **argv)
{
    double target_w = 4.5;
    int dur_min = 30;
    read_conf(&target_w, &dur_min);
    if (argc >= 2) {
        double v = atof(argv[1]);
        if (v >= 2.0 && v <= 10.0) target_w = clamp_d(v, 3.0, 8.0);
    }
    if (argc >= 3) {
        int d = atoi(argv[2]);
        if (d == 0 || d == 15 || d == 30 || d == 60) dur_min = d;
    }

    for (int fd = 3; fd < 64; fd++) close(fd);
    signal(SIGTERM, on_stop);
    signal(SIGINT, on_stop);
    signal(SIGHUP, on_hup);

    FILE *pf = fopen(PID_PATH, "w");
    if (pf) {
        fprintf(pf, "%d\n", (int)getpid());
        fclose(pf);
    }

    write_str(WL_LOCK, WL_NAME);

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
    double duty = 0.25;
    g_duty_milli = (int)(duty * 1000.0);

    uint64_t start_us = mono_us();
    uint64_t last_emit_us = 0;
    const char *stop_reason = "";

    while (!g_stop) {
        if (g_reload) {
            g_reload = 0;
            int prev_dur = dur_min;
            read_conf(&target_w, &dur_min);
            if (dur_min != prev_dur) start_us = mono_us();
        }

        read_sensors(&sn);
        ema_w = 0.45 * sn.self_w + 0.55 * ema_w;

        /* Elapsed & timer check */
        int elapsed_s = (int)((mono_us() - start_us) / 1000000ULL);
        int rem_sec = (dur_min > 0) ? (dur_min * 60 - elapsed_s) : 0;
        if (dur_min > 0 && rem_sec <= 0) {
            rem_sec = 0;
            stop_reason = "定时结束";
            break;
        }

        /* Hard safety interlocks */
        if (sn.bat_c >= 43.0 || sn.cpu_c >= 80.0) {
            stop_reason = "温控保护";
            break;
        }
        if ((!sn.usb_online || sn.otg_out) && sn.bat_pct <= 20) {
            stop_reason = "低电量保护";
            break;
        }

        /* Thermal derating cap */
        double max_duty = 1.0;
        int throttled = 0;
        if (sn.bat_c >= 40.0) {
            double c_bat = (42.5 - sn.bat_c) / 2.5;
            if (c_bat < 0.0) c_bat = 0.0;
            if (c_bat < max_duty) max_duty = c_bat;
            throttled = 1;
        }
        if (sn.cpu_c >= 72.0) {
            double c_cpu = (78.0 - sn.cpu_c) / 6.0;
            if (c_cpu < 0.0) c_cpu = 0.0;
            if (c_cpu < max_duty) max_duty = c_cpu;
            throttled = 1;
        }

        /* Closed-loop proportional duty update */
        double err = target_w - ema_w;
        double delta = clamp_d(0.08 * err, -0.10, 0.10);
        duty = clamp_d(duty + delta, 0.0, max_duty);
        g_duty_milli = (int)(duty * 1000.0 + 0.5);

        uint64_t now_us = mono_us();
        if (last_emit_us == 0 || (now_us - last_emit_us) >= 1000000ULL) {
            last_emit_us = now_us;
            write_status(1, target_w, ema_w, (int)(duty * 100.0 + 0.5),
                         (int)(sn.cpu_c + 0.5), (int)(sn.bat_c + 0.5),
                         rem_sec, dur_min, throttled, (int)g_sched_idle_ok, "");
        }

        usleep(500000);
    }

    g_stop = 1;
    g_duty_milli = 0;
    for (int i = 0; i < started; i++)
        pthread_join(th[i], NULL);

    read_sensors(&sn);
    write_status(0, target_w, sn.self_w, 0,
                 (int)(sn.cpu_c + 0.5), (int)(sn.bat_c + 0.5),
                 0, dur_min, 0, (int)g_sched_idle_ok, stop_reason);
    write_str(WL_UNLOCK, WL_NAME);
    unlink(PID_PATH);
    return 0;
}
