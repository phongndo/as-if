#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

#ifdef BUILD_KERNELS
extern float as_if_norm_pdf_f_cr(float x) __attribute__((const));
extern float as_if_log_norm_pdf_f_cr(float x) __attribute__((const));
extern float as_if_cauchy_cdff_cr(float x) __attribute__((const));
extern float as_if_cauchy_pdff_cr(float x) __attribute__((const));

int opt_npdf_gt_01(float x)   { return as_if_norm_pdf_f_cr(x) > 0.1f; }
int opt_npdf_lt_005(float x)  { return as_if_norm_pdf_f_cr(x) < 0.05f; }
int opt_npdf_gt_05(float x)   { return as_if_norm_pdf_f_cr(x) > 0.5f; }
int opt_npdf_ugt_01(float x)  { return !(as_if_norm_pdf_f_cr(x) <= 0.1f); }

int opt_lnpdf_gt_m2(float x)  { return as_if_log_norm_pdf_f_cr(x) > -2.0f; }
int opt_lnpdf_lt_m5(float x)  { return as_if_log_norm_pdf_f_cr(x) < -5.0f; }
int opt_lnpdf_gt_0(float x)   { return as_if_log_norm_pdf_f_cr(x) > 0.0f; }
int opt_lnpdf_eq_max(float x) { return as_if_log_norm_pdf_f_cr(x) == -0.9189385f; }

int opt_ccdf_lt_075(float x)  { return as_if_cauchy_cdff_cr(x) < 0.75f; }
int opt_ccdf_gt_025(float x)  { return as_if_cauchy_cdff_cr(x) > 0.25f; }
int opt_ccdf_eq_05(float x)   { return as_if_cauchy_cdff_cr(x) == 0.5f; }
int opt_ccdf_gt_1(float x)    { return as_if_cauchy_cdff_cr(x) > 1.0f; }

int opt_cpdf_gt_01(float x)   { return as_if_cauchy_pdff_cr(x) > 0.1f; }
int opt_cpdf_lt_005(float x)  { return as_if_cauchy_pdff_cr(x) < 0.05f; }
int opt_cpdf_lt_0(float x)    { return as_if_cauchy_pdff_cr(x) < 0.0f; }
int opt_cpdf_ugt_01(float x)  { return !(as_if_cauchy_pdff_cr(x) <= 0.1f); }
#else
#include "../../kernels/x86_64/math_core_cr.h"

extern int opt_npdf_gt_01(float);
extern int opt_npdf_lt_005(float);
extern int opt_npdf_gt_05(float);
extern int opt_npdf_ugt_01(float);
extern int opt_lnpdf_gt_m2(float);
extern int opt_lnpdf_lt_m5(float);
extern int opt_lnpdf_gt_0(float);
extern int opt_lnpdf_eq_max(float);
extern int opt_ccdf_lt_075(float);
extern int opt_ccdf_gt_025(float);
extern int opt_ccdf_eq_05(float);
extern int opt_ccdf_gt_1(float);
extern int opt_cpdf_gt_01(float);
extern int opt_cpdf_lt_005(float);
extern int opt_cpdf_lt_0(float);
extern int opt_cpdf_ugt_01(float);

typedef struct { int tid, nt; uint64_t diffs; } Job;
static void *worker(void *vp) {
    Job *j = (Job *)vp;
    uint64_t lo = (1ULL << 32) * (uint64_t)j->tid / (uint64_t)j->nt;
    uint64_t hi = (1ULL << 32) * (uint64_t)(j->tid + 1) / (uint64_t)j->nt;
    uint64_t d = 0;
    for (uint64_t u = lo; u < hi; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float y0 = as_if_norm_pdf_f_cr(x);
        float y1 = as_if_log_norm_pdf_f_cr(x);
        float y2 = as_if_cauchy_cdff_cr(x);
        float y3 = as_if_cauchy_pdff_cr(x);
        if (opt_npdf_gt_01(x)   != (y0 > 0.1f))        d++;
        if (opt_npdf_lt_005(x)  != (y0 < 0.05f))       d++;
        if (opt_npdf_gt_05(x)   != (y0 > 0.5f))        d++;
        if (opt_npdf_ugt_01(x)  != !(y0 <= 0.1f))      d++;
        if (opt_lnpdf_gt_m2(x)  != (y1 > -2.0f))       d++;
        if (opt_lnpdf_lt_m5(x)  != (y1 < -5.0f))       d++;
        if (opt_lnpdf_gt_0(x)   != (y1 > 0.0f))        d++;
        if (opt_lnpdf_eq_max(x) != (y1 == -0.9189385f)) d++;
        if (opt_ccdf_lt_075(x)  != (y2 < 0.75f))       d++;
        if (opt_ccdf_gt_025(x)  != (y2 > 0.25f))       d++;
        if (opt_ccdf_eq_05(x)   != (y2 == 0.5f))       d++;
        if (opt_ccdf_gt_1(x)    != (y2 > 1.0f))        d++;
        if (opt_cpdf_gt_01(x)   != (y3 > 0.1f))        d++;
        if (opt_cpdf_lt_005(x)  != (y3 < 0.05f))       d++;
        if (opt_cpdf_lt_0(x)    != (y3 < 0.0f))        d++;
        if (opt_cpdf_ugt_01(x)  != !(y3 <= 0.1f))      d++;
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
    printf("dist-native: %llu / 68719476736 diffs (16 kernels x all 2^32, %.2f s) %s\n",
           (unsigned long long)tot, dt, tot ? "FAIL" : "PASS");
    if (tot) return 1;

    const int N = 4096, REPS = 2000;
    float xs[4096];
    for (int i = 0; i < N; ++i) xs[i] = -4.0f + 8.0f * ((float)i / (float)(N - 1));
    volatile uint64_t sink = 0;
    double a0 = now_s(); uint64_t c0 = 0;
    for (int r = 0; r < REPS; ++r) for (int i = 0; i < N; ++i) c0 += (uint64_t)opt_npdf_gt_01(xs[i]);
    double a1 = now_s(); uint64_t c1 = 0;
    for (int r = 0; r < REPS; ++r) for (int i = 0; i < N; ++i) c1 += (uint64_t)(as_if_norm_pdf_f_cr(xs[i]) > 0.1f);
    double a2 = now_s(); uint64_t c2 = 0;
    for (int r = 0; r < REPS; ++r) for (int i = 0; i < N; ++i) c2 += (uint64_t)opt_lnpdf_gt_m2(xs[i]);
    double a3 = now_s(); uint64_t c3 = 0;
    for (int r = 0; r < REPS; ++r) for (int i = 0; i < N; ++i) c3 += (uint64_t)(as_if_log_norm_pdf_f_cr(xs[i]) > -2.0f);
    double a4 = now_s(); uint64_t c4 = 0;
    for (int r = 0; r < REPS; ++r) for (int i = 0; i < N; ++i) c4 += (uint64_t)opt_ccdf_lt_075(xs[i]);
    double a5 = now_s(); uint64_t c5 = 0;
    for (int r = 0; r < REPS; ++r) for (int i = 0; i < N; ++i) c5 += (uint64_t)(as_if_cauchy_cdff_cr(xs[i]) < 0.75f);
    double a6 = now_s(); uint64_t c6 = 0;
    for (int r = 0; r < REPS; ++r) for (int i = 0; i < N; ++i) c6 += (uint64_t)opt_cpdf_gt_01(xs[i]);
    double a7 = now_s(); uint64_t c7 = 0;
    for (int r = 0; r < REPS; ++r) for (int i = 0; i < N; ++i) c7 += (uint64_t)(as_if_cauchy_pdff_cr(xs[i]) > 0.1f);
    double a8 = now_s();
    sink = c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7;
    printf("dist-bench: npdf>0.1 %.2fx | lnpdf>-2 %.2fx | ccdf<0.75 %.2fx | cpdf>0.1 %.2fx (sink=%llu)\n",
           (a2 - a1) / (a1 - a0), (a4 - a3) / (a3 - a2),
           (a6 - a5) / (a5 - a4), (a8 - a7) / (a7 - a6),
           (unsigned long long)sink);
    return 0;
}
#endif
