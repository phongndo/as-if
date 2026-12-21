/* Compare 12 predicates compiled with the pass `as-if-lambertw` (llvm/LambertW.h) on every
 * binary32 input with the scalar as_if_{lambert_w0,cloglog,invcloglog,softsign}f_cr. This
 * tests the pass, not the accuracy of the scalar reference. Includes ordered, unordered
 * and swapped predicates and thresholds at the edge of the range. Then time them.
 */
#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include "../sweep_threads.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

#ifdef BUILD_KERNELS
extern float lambert_w0f(float x) __attribute__((const));
extern float cloglogf(float x) __attribute__((const));
extern float invcloglogf(float x) __attribute__((const));
extern float softsignf(float x) __attribute__((const));

int k_lw_lt_1(float x)    { return lambert_w0f(x) < 1.0f; }
int k_lw_gt_m05(float x)  { return lambert_w0f(x) > -0.5f; }
int k_lw_lt_m1(float x)   { return lambert_w0f(x) < -1.0f; }
int k_lw_ult_1(float x)   { return !(lambert_w0f(x) >= 1.0f); }
int k_cl_lt_0(float x)    { return cloglogf(x) < 0.0f; }
int k_cl_gt_m1(float x)   { return cloglogf(x) > -1.0f; }
int k_cl_ult_0(float x)   { return !(cloglogf(x) >= 0.0f); }
int k_ic_gt_05(float x)   { return invcloglogf(x) > 0.5f; }
int k_ic_gt_1(float x)    { return invcloglogf(x) > 1.0f; }
int k_ss_lt_05(float x)   { return softsignf(x) < 0.5f; }
int k_ss_lt_m1(float x)   { return softsignf(x) < -1.0f; }
int k_ss_ge_swap(float x) { return 0.25f <= softsignf(x); }

size_t bench_lw_lt_1(const float *in, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; ++i) c += (size_t)(lambert_w0f(in[i]) < 1.0f);
    return c;
}
size_t bench_cl_lt_0(const float *in, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; ++i) c += (size_t)(cloglogf(in[i]) < 0.0f);
    return c;
}
size_t bench_ic_gt_05(const float *in, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; ++i) c += (size_t)(invcloglogf(in[i]) > 0.5f);
    return c;
}
size_t bench_ss_lt_05(const float *in, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; ++i) c += (size_t)(softsignf(in[i]) < 0.5f);
    return c;
}
#else
#include "../../kernels/x86_64/math_core_cr.h"

extern int k_lw_lt_1(float x);
extern int k_lw_gt_m05(float x);
extern int k_lw_lt_m1(float x);
extern int k_lw_ult_1(float x);
extern int k_cl_lt_0(float x);
extern int k_cl_gt_m1(float x);
extern int k_cl_ult_0(float x);
extern int k_ic_gt_05(float x);
extern int k_ic_gt_1(float x);
extern int k_ss_lt_05(float x);
extern int k_ss_lt_m1(float x);
extern int k_ss_ge_swap(float x);
extern size_t bench_lw_lt_1(const float *in, size_t n);
extern size_t bench_cl_lt_0(const float *in, size_t n);
extern size_t bench_ic_gt_05(const float *in, size_t n);
extern size_t bench_ss_lt_05(const float *in, size_t n);

static uint64_t now_ns(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

typedef struct { uint64_t lo, hi, diffs; } Job;

static void *worker(void *vp) {
    Job *j = (Job *)vp;
    uint64_t d = 0;
    for (uint64_t u = j->lo; u < j->hi; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float lw = as_if_lambert_w0f_cr(x);
        float cl = as_if_cloglogf_cr(x);
        float ic = as_if_invcloglogf_cr(x);
        float ss = as_if_softsignf_cr(x);
        if (k_lw_lt_1(x)    != (lw < 1.0f))      ++d;
        if (k_lw_gt_m05(x)  != (lw > -0.5f))     ++d;
        if (k_lw_lt_m1(x)   != (lw < -1.0f))     ++d;
        if (k_lw_ult_1(x)   != !(lw >= 1.0f))    ++d;
        if (k_cl_lt_0(x)    != (cl < 0.0f))      ++d;
        if (k_cl_gt_m1(x)   != (cl > -1.0f))     ++d;
        if (k_cl_ult_0(x)   != !(cl >= 0.0f))    ++d;
        if (k_ic_gt_05(x)   != (ic > 0.5f))      ++d;
        if (k_ic_gt_1(x)    != (ic > 1.0f))      ++d;
        if (k_ss_lt_05(x)   != (ss < 0.5f))      ++d;
        if (k_ss_lt_m1(x)   != (ss < -1.0f))     ++d;
        if (k_ss_ge_swap(x) != (0.25f <= ss))    ++d;
    }
    j->diffs = d;
    return NULL;
}

int main(void) {
    const int NT = 16;
    SweepThread th[16];
    Job jobs[16];
    uint64_t t0 = now_ns();
    for (int t = 0; t < NT; ++t) {
        jobs[t].lo = (1ULL << 32) * t / NT;
        jobs[t].hi = (1ULL << 32) * (t + 1) / NT;
        jobs[t].diffs = 0;
        sweep_start(&th[t], worker, &jobs[t]);
    }
    uint64_t diffs = 0;
    for (int t = 0; t < NT; ++t) { sweep_join(&th[t]); diffs += jobs[t].diffs; }
    double sec = (double)(now_ns() - t0) * 1e-9;
    printf("lambertw-native: %llu / 51539607552 diffs (12 kernels x all 2^32, %.2f s) %s\n",
           (unsigned long long)diffs, sec, diffs == 0 ? "PASS" : "FAIL");
    if (diffs != 0) return 1;

    enum { N = 65536, REPS = 200 };
    float *buf = (float *)aligned_alloc(64, N * sizeof(float));
    uint32_t rng = 0x72727272u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        buf[i] = 0.05f + 0.90f * ((float)(rng >> 8) * (1.0f / 16777216.0f));
    }
    size_t sink = 0;
    uint64_t a0, a1, b0, b1;

    a0 = now_ns(); for (int r = 0; r < REPS; ++r) sink += bench_lw_lt_1(buf, N); a1 = now_ns();
    b0 = now_ns(); for (int r = 0; r < 4; ++r) for (int i = 0; i < N; ++i) sink += (as_if_lambert_w0f_cr(buf[i]) < 1.0f); b1 = now_ns();
    double lw_opt = (double)(a1 - a0) / ((double)REPS * N), lw_cr = (double)(b1 - b0) / (4.0 * N);

    a0 = now_ns(); for (int r = 0; r < REPS; ++r) sink += bench_cl_lt_0(buf, N); a1 = now_ns();
    b0 = now_ns(); for (int r = 0; r < 4; ++r) for (int i = 0; i < N; ++i) sink += (as_if_cloglogf_cr(buf[i]) < 0.0f); b1 = now_ns();
    double cl_opt = (double)(a1 - a0) / ((double)REPS * N), cl_cr = (double)(b1 - b0) / (4.0 * N);

    a0 = now_ns(); for (int r = 0; r < REPS; ++r) sink += bench_ic_gt_05(buf, N); a1 = now_ns();
    b0 = now_ns(); for (int r = 0; r < 4; ++r) for (int i = 0; i < N; ++i) sink += (as_if_invcloglogf_cr(buf[i]) > 0.5f); b1 = now_ns();
    double ic_opt = (double)(a1 - a0) / ((double)REPS * N), ic_cr = (double)(b1 - b0) / (4.0 * N);

    a0 = now_ns(); for (int r = 0; r < REPS; ++r) sink += bench_ss_lt_05(buf, N); a1 = now_ns();
    b0 = now_ns(); for (int r = 0; r < 4; ++r) for (int i = 0; i < N; ++i) sink += (as_if_softsignf_cr(buf[i]) < 0.5f); b1 = now_ns();
    double ss_opt = (double)(a1 - a0) / ((double)REPS * N), ss_cr = (double)(b1 - b0) / (4.0 * N);

    printf("lambertw-bench: lw<1 %.4f vs %.4f ns/el (%.2fx) | cloglog<0 %.4f vs %.4f ns/el (%.2fx) | invcloglog>0.5 %.4f vs %.4f ns/el (%.2fx) | softsign<0.5 %.4f vs %.4f ns/el (%.2fx) (sink=%zu)\n",
           lw_opt, lw_cr, lw_cr / lw_opt,
           cl_opt, cl_cr, cl_cr / cl_opt,
           ic_opt, ic_cr, ic_cr / ic_opt,
           ss_opt, ss_cr, ss_cr / ss_opt, sink);
    free(buf);
    return 0;
}
#endif
