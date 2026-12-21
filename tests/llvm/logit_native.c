/* Compare 10 predicates compiled with the pass `as-if-logit` (llvm/Logit.h) on every
 * binary32 input with the scalar as_if_logitf_cr and as_if_log1mexpf_cr. This tests the
 * pass, not the accuracy of the scalar reference. Includes ordered, unordered and swapped
 * predicates and the domain edges. Then time them.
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
extern float logitf(float x) __attribute__((const));
extern float log1mexpf(float x) __attribute__((const));

int k_logit_lt_0(float x)    { return logitf(x) < 0.0f; }
int k_logit_gt_2(float x)    { return logitf(x) > 2.0f; }
int k_logit_le_m3(float x)   { return logitf(x) <= -3.0f; }
int k_logit_ge_swap(float x) { return 1.5f <= logitf(x); }
int k_logit_ult_0(float x)   { return !(logitf(x) >= 0.0f); }
int k_l1m_lt_m1(float x)     { return log1mexpf(x) < -1.0f; }
int k_l1m_gt_m05(float x)    { return log1mexpf(x) > -0.5f; }
int k_l1m_gt_0(float x)      { return log1mexpf(x) > 0.0f; }
int k_l1m_le_m5(float x)     { return log1mexpf(x) <= -5.0f; }
int k_l1m_ugt_m1(float x)    { return !(log1mexpf(x) <= -1.0f); }

size_t bench_logit_lt_0(const float *in, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; ++i) c += (size_t)(logitf(in[i]) < 0.0f);
    return c;
}
size_t bench_l1m_lt_m1(const float *in, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; ++i) c += (size_t)(log1mexpf(in[i]) < -1.0f);
    return c;
}
#else
#include "../../kernels/x86_64/math_core_cr.h"

extern int k_logit_lt_0(float x);
extern int k_logit_gt_2(float x);
extern int k_logit_le_m3(float x);
extern int k_logit_ge_swap(float x);
extern int k_logit_ult_0(float x);
extern int k_l1m_lt_m1(float x);
extern int k_l1m_gt_m05(float x);
extern int k_l1m_gt_0(float x);
extern int k_l1m_le_m5(float x);
extern int k_l1m_ugt_m1(float x);
extern size_t bench_logit_lt_0(const float *in, size_t n);
extern size_t bench_l1m_lt_m1(const float *in, size_t n);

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
        float lg = as_if_logitf_cr(x);
        float lm = as_if_log1mexpf_cr(x);
        if (k_logit_lt_0(x)    != (lg < 0.0f))      ++d;
        if (k_logit_gt_2(x)    != (lg > 2.0f))      ++d;
        if (k_logit_le_m3(x)   != (lg <= -3.0f))    ++d;
        if (k_logit_ge_swap(x) != (1.5f <= lg))     ++d;
        if (k_logit_ult_0(x)   != !(lg >= 0.0f))    ++d;
        if (k_l1m_lt_m1(x)     != (lm < -1.0f))     ++d;
        if (k_l1m_gt_m05(x)    != (lm > -0.5f))     ++d;
        if (k_l1m_gt_0(x)      != (lm > 0.0f))      ++d;
        if (k_l1m_le_m5(x)     != (lm <= -5.0f))    ++d;
        if (k_l1m_ugt_m1(x)    != !(lm <= -1.0f))   ++d;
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
    printf("logit-native: %llu / 42,949,672,960 diffs (10 kernels x all 2^32, %.2f s) %s\n",
           (unsigned long long)diffs, sec, diffs ? "FAIL" : "PASS");
    if (diffs) return 1;

    enum { N = 1 << 20 };
    float *in1 = (float *)malloc(N * sizeof(float));
    float *in2 = (float *)malloc(N * sizeof(float));
    uint32_t rng = 0x64646464u;
    for (size_t i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) * (1.0f / 16777216.0f);
        in1[i] = 0.01f + 0.98f * u;
        in2[i] = 0.05f + 5.0f * u;
    }
    uint64_t a0 = now_ns(); size_t c1_a = bench_logit_lt_0(in1, N); uint64_t a1 = now_ns();
    size_t c1_r = 0;
    uint64_t r0 = now_ns(); for (size_t i = 0; i < N; ++i) c1_r += (size_t)(as_if_logitf_cr(in1[i]) < 0.0f); uint64_t r1 = now_ns();
    double ta1 = (double)(a1 - a0) / (double)N, tr1 = (double)(r1 - r0) / (double)N;

    uint64_t b0 = now_ns(); size_t c2_a = bench_l1m_lt_m1(in2, N); uint64_t b1 = now_ns();
    size_t c2_r = 0;
    uint64_t s0 = now_ns(); for (size_t i = 0; i < N; ++i) c2_r += (size_t)(as_if_log1mexpf_cr(in2[i]) < -1.0f); uint64_t s1 = now_ns();
    double ta2 = (double)(b1 - b0) / (double)N, tr2 = (double)(s1 - s0) / (double)N;

    printf("  logitf(x)<0.0f    : as-if=%.4f ns/el | cr=%.4f ns/el (%.2fx speedup, cnt=%zu/%zu)\n", ta1, tr1, tr1 / ta1, c1_a, c1_r);
    printf("  log1mexpf(x)<-1.0f: as-if=%.4f ns/el | cr=%.4f ns/el (%.2fx speedup, cnt=%zu/%zu)\n", ta2, tr2, tr2 / ta2, c2_a, c2_r);
    free(in1); free(in2);
    return (c1_a != c1_r || c2_a != c2_r) ? 1 : 0;
}
#endif
