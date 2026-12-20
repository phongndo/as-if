#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

#ifdef BUILD_KERNELS
extern float as_if_invsoftplusf_cr(float x) __attribute__((const));
extern float as_if_exp_neg_sqf_cr(float x) __attribute__((const));
extern float as_if_logcoshf_cr(float x) __attribute__((const));

int opt_isp_lt_0(float x)   { return as_if_invsoftplusf_cr(x) < 0.0f; }
int opt_isp_gt_2(float x)   { return as_if_invsoftplusf_cr(x) > 2.0f; }
int opt_isp_eq_ninf(float x){ return as_if_invsoftplusf_cr(x) == -INFINITY; }
int opt_isp_ult_0(float x)  { return !(as_if_invsoftplusf_cr(x) >= 0.0f); }

int opt_ens_gt_05(float x)  { return as_if_exp_neg_sqf_cr(x) > 0.5f; }
int opt_ens_lt_01(float x)  { return as_if_exp_neg_sqf_cr(x) < 0.1f; }
int opt_ens_eq_1(float x)   { return as_if_exp_neg_sqf_cr(x) == 1.0f; }
int opt_ens_gt_1(float x)   { return as_if_exp_neg_sqf_cr(x) > 1.0f; }

int opt_lc_lt_1(float x)    { return as_if_logcoshf_cr(x) < 1.0f; }
int opt_lc_gt_5(float x)    { return as_if_logcoshf_cr(x) > 5.0f; }
int opt_lc_eq_0(float x)    { return as_if_logcoshf_cr(x) == 0.0f; }
int opt_lc_lt_0(float x)    { return as_if_logcoshf_cr(x) < 0.0f; }
#else
#include "../../kernels/x86_64/math_core_cr.h"

extern int opt_isp_lt_0(float);
extern int opt_isp_gt_2(float);
extern int opt_isp_eq_ninf(float);
extern int opt_isp_ult_0(float);
extern int opt_ens_gt_05(float);
extern int opt_ens_lt_01(float);
extern int opt_ens_eq_1(float);
extern int opt_ens_gt_1(float);
extern int opt_lc_lt_1(float);
extern int opt_lc_gt_5(float);
extern int opt_lc_eq_0(float);
extern int opt_lc_lt_0(float);

typedef struct { int tid, nt; uint64_t diffs; } Job;
static void *worker(void *vp) {
    Job *j = (Job *)vp;
    uint64_t lo = (1ULL << 32) * (uint64_t)j->tid / (uint64_t)j->nt;
    uint64_t hi = (1ULL << 32) * (uint64_t)(j->tid + 1) / (uint64_t)j->nt;
    uint64_t d = 0;
    for (uint64_t u = lo; u < hi; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float y0 = as_if_invsoftplusf_cr(x);
        float y1 = as_if_exp_neg_sqf_cr(x);
        float y2 = as_if_logcoshf_cr(x);
        if (opt_isp_lt_0(x)    != (y0 < 0.0f))      d++;
        if (opt_isp_gt_2(x)    != (y0 > 2.0f))      d++;
        if (opt_isp_eq_ninf(x) != (y0 == -INFINITY)) d++;
        if (opt_isp_ult_0(x)   != !(y0 >= 0.0f))    d++;
        if (opt_ens_gt_05(x)   != (y1 > 0.5f))      d++;
        if (opt_ens_lt_01(x)   != (y1 < 0.1f))      d++;
        if (opt_ens_eq_1(x)    != (y1 == 1.0f))     d++;
        if (opt_ens_gt_1(x)    != (y1 > 1.0f))      d++;
        if (opt_lc_lt_1(x)     != (y2 < 1.0f))      d++;
        if (opt_lc_gt_5(x)     != (y2 > 5.0f))      d++;
        if (opt_lc_eq_0(x)     != (y2 == 0.0f))     d++;
        if (opt_lc_lt_0(x)     != (y2 < 0.0f))      d++;
    }
    j->diffs = d;
    return NULL;
}

static double now_s(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

int main(void) {
    double t0 = now_s();
    Job js[16]; pthread_t th[16];
    for (int t = 0; t < 16; ++t) { js[t] = (Job){ t, 16, 0 }; pthread_create(&th[t], NULL, worker, &js[t]); }
    uint64_t tot = 0;
    for (int t = 0; t < 16; ++t) { pthread_join(th[t], NULL); tot += js[t].diffs; }
    double dt = now_s() - t0;
    printf("gaussian-native: %llu / 51539607552 diffs (12 kernels x all 2^32, %.2f s) %s\n",
           (unsigned long long)tot, dt, tot ? "FAIL" : "PASS");
    if (tot) return 1;

    const int N = 4096, REPS = 2000;
    float xs0[4096], xs1[4096];
    for (int i = 0; i < N; ++i) {
        xs0[i] = 0.05f + 8.0f * ((float)i / (float)(N - 1));
        xs1[i] = -4.0f + 8.0f * ((float)i / (float)(N - 1));
    }
    volatile uint64_t sink = 0;
    double a0 = now_s(); uint64_t c0 = 0;
    for (int r = 0; r < REPS; ++r) for (int i = 0; i < N; ++i) c0 += (uint64_t)opt_isp_lt_0(xs0[i]);
    double a1 = now_s(); uint64_t c1 = 0;
    for (int r = 0; r < REPS; ++r) for (int i = 0; i < N; ++i) c1 += (uint64_t)(as_if_invsoftplusf_cr(xs0[i]) < 0.0f);
    double a2 = now_s(); uint64_t c2 = 0;
    for (int r = 0; r < REPS; ++r) for (int i = 0; i < N; ++i) c2 += (uint64_t)opt_ens_gt_05(xs1[i]);
    double a3 = now_s(); uint64_t c3 = 0;
    for (int r = 0; r < REPS; ++r) for (int i = 0; i < N; ++i) c3 += (uint64_t)(as_if_exp_neg_sqf_cr(xs1[i]) > 0.5f);
    double a4 = now_s(); uint64_t c4 = 0;
    for (int r = 0; r < REPS; ++r) for (int i = 0; i < N; ++i) c4 += (uint64_t)opt_lc_lt_1(xs1[i]);
    double a5 = now_s(); uint64_t c5 = 0;
    for (int r = 0; r < REPS; ++r) for (int i = 0; i < N; ++i) c5 += (uint64_t)(as_if_logcoshf_cr(xs1[i]) < 1.0f);
    double a6 = now_s();
    sink = c0 + c1 + c2 + c3 + c4 + c5;
    double inv = 1e9 / ((double)N * REPS);
    printf("gaussian-bench: isp<0 %.4f vs %.4f ns/el (%.2fx) | ens>0.5 %.4f vs %.4f ns/el (%.2fx) | lc<1 %.4f vs %.4f ns/el (%.2fx) (sink=%llu)\n",
           (a1 - a0) * inv, (a2 - a1) * inv, (a2 - a1) / (a1 - a0),
           (a3 - a2) * inv, (a4 - a3) * inv, (a4 - a3) / (a3 - a2),
           (a5 - a4) * inv, (a6 - a5) * inv, (a6 - a5) / (a5 - a4),
           (unsigned long long)sink);
    return 0;
}
#endif
