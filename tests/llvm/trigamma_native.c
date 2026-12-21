/* Compare 12 predicates compiled with the pass `as-if-trigamma` (llvm/Trigamma.h) on every
 * binary32 input with the scalar as_if_{trigamma,logndtr,exprel,logerfc}f_cr. This tests
 * the pass, not the accuracy of the scalar reference. Includes ordered, unordered and
 * swapped predicates and constant folds. Then time them.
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
extern float trigammaf(float x) __attribute__((const));
extern float logndtrf(float x) __attribute__((const));
extern float exprelf(float x) __attribute__((const));
extern float logerfcf(float x) __attribute__((const));

int k_tg_lt_1(float x)     { return trigammaf(x) < 1.0f; }
int k_tg_gt_2(float x)     { return trigammaf(x) > 2.0f; }
int k_tg_le_0(float x)     { return trigammaf(x) <= 0.0f; }
int k_tg_ult_1(float x)    { return !(trigammaf(x) >= 1.0f); }
int k_ln_lt_m1(float x)    { return logndtrf(x) < -1.0f; }
int k_ln_gt_m02(float x)   { return logndtrf(x) > -0.2f; }
int k_ln_gt_0(float x)     { return logndtrf(x) > 0.0f; }
int k_er_gt_2(float x)     { return exprelf(x) > 2.0f; }
int k_er_le_05(float x)    { return exprelf(x) <= 0.5f; }
int k_er_lt_0(float x)     { return exprelf(x) < 0.0f; }
int k_le_lt_m2(float x)    { return logerfcf(x) < -2.0f; }
int k_le_ge_swap(float x)  { return 0.5f <= logerfcf(x); }

size_t bench_tg_lt_1(const float *in, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; ++i) c += (size_t)(trigammaf(in[i]) < 1.0f);
    return c;
}
size_t bench_ln_lt_m1(const float *in, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; ++i) c += (size_t)(logndtrf(in[i]) < -1.0f);
    return c;
}
size_t bench_er_gt_2(const float *in, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; ++i) c += (size_t)(exprelf(in[i]) > 2.0f);
    return c;
}
size_t bench_le_lt_m2(const float *in, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; ++i) c += (size_t)(logerfcf(in[i]) < -2.0f);
    return c;
}
#else
#include "../../kernels/x86_64/math_core_cr.h"

extern int k_tg_lt_1(float x);
extern int k_tg_gt_2(float x);
extern int k_tg_le_0(float x);
extern int k_tg_ult_1(float x);
extern int k_ln_lt_m1(float x);
extern int k_ln_gt_m02(float x);
extern int k_ln_gt_0(float x);
extern int k_er_gt_2(float x);
extern int k_er_le_05(float x);
extern int k_er_lt_0(float x);
extern int k_le_lt_m2(float x);
extern int k_le_ge_swap(float x);
extern size_t bench_tg_lt_1(const float *in, size_t n);
extern size_t bench_ln_lt_m1(const float *in, size_t n);
extern size_t bench_er_gt_2(const float *in, size_t n);
extern size_t bench_le_lt_m2(const float *in, size_t n);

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
        float tg = as_if_trigammaf_cr(x);
        float ln = as_if_logndtrf_cr(x);
        float er = as_if_exprelf_cr(x);
        float le = as_if_logerfcf_cr(x);
        if (k_tg_lt_1(x)    != (tg < 1.0f))      ++d;
        if (k_tg_gt_2(x)    != (tg > 2.0f))      ++d;
        if (k_tg_le_0(x)    != (tg <= 0.0f))     ++d;
        if (k_tg_ult_1(x)   != !(tg >= 1.0f))    ++d;
        if (k_ln_lt_m1(x)   != (ln < -1.0f))     ++d;
        if (k_ln_gt_m02(x)  != (ln > -0.2f))     ++d;
        if (k_ln_gt_0(x)    != (ln > 0.0f))      ++d;
        if (k_er_gt_2(x)    != (er > 2.0f))      ++d;
        if (k_er_le_05(x)   != (er <= 0.5f))     ++d;
        if (k_er_lt_0(x)    != (er < 0.0f))      ++d;
        if (k_le_lt_m2(x)   != (le < -2.0f))     ++d;
        if (k_le_ge_swap(x) != (0.5f <= le))     ++d;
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
    printf("trigamma-native: %llu / 51,539,607,552 diffs (12 kernels x all 2^32, %.2f s) %s\n",
           (unsigned long long)diffs, sec, diffs ? "FAIL" : "PASS");
    if (diffs) return 1;

    enum { N = 1 << 20 };
    float *in1 = (float *)malloc(N * sizeof(float));
    float *in2 = (float *)malloc(N * sizeof(float));
    uint32_t rng = 0x68686868u;
    for (size_t i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) * (1.0f / 16777216.0f);
        in1[i] = 0.05f + 6.0f * u;
        in2[i] = -4.0f + 8.0f * u;
    }
    uint64_t a0 = now_ns(); size_t c1_a = bench_tg_lt_1(in1, N); uint64_t a1 = now_ns();
    size_t c1_r = 0;
    uint64_t r0 = now_ns(); for (size_t i = 0; i < N; ++i) c1_r += (size_t)(as_if_trigammaf_cr(in1[i]) < 1.0f); uint64_t r1 = now_ns();
    uint64_t b0 = now_ns(); size_t c2_a = bench_ln_lt_m1(in2, N); uint64_t b1 = now_ns();
    size_t c2_r = 0;
    uint64_t s0 = now_ns(); for (size_t i = 0; i < N; ++i) c2_r += (size_t)(as_if_logndtrf_cr(in2[i]) < -1.0f); uint64_t s1 = now_ns();
    uint64_t c0 = now_ns(); size_t c3_a = bench_er_gt_2(in2, N); uint64_t c1 = now_ns();
    size_t c3_r = 0;
    uint64_t u0 = now_ns(); for (size_t i = 0; i < N; ++i) c3_r += (size_t)(as_if_exprelf_cr(in2[i]) > 2.0f); uint64_t u1 = now_ns();
    uint64_t d0 = now_ns(); size_t c4_a = bench_le_lt_m2(in2, N); uint64_t d1 = now_ns();
    size_t c4_r = 0;
    uint64_t v0 = now_ns(); for (size_t i = 0; i < N; ++i) c4_r += (size_t)(as_if_logerfcf_cr(in2[i]) < -2.0f); uint64_t v1 = now_ns();

    printf("trigamma-bench: tg<1 %.2fx (c=%zu/%zu) | logndtr<-1 %.2fx (c=%zu/%zu) | exprel>2 %.2fx (c=%zu/%zu) | logerfc<-2 %.2fx (c=%zu/%zu)\n",
           (double)(r1 - r0) / (double)(a1 - a0), c1_a, c1_r,
           (double)(s1 - s0) / (double)(b1 - b0), c2_a, c2_r,
           (double)(u1 - u0) / (double)(c1 - c0), c3_a, c3_r,
           (double)(v1 - v0) / (double)(d1 - d0), c4_a, c4_r);
    free(in1); free(in2);
    return (c1_a != c1_r || c2_a != c2_r || c3_a != c3_r || c4_a != c4_r) ? 1 : 0;
}
#endif
