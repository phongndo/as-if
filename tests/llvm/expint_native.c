/* Compare 12 predicates compiled with the pass `as-if-expint` (llvm/ExpInt.h) on every
 * binary32 input with the scalar as_if_{e1,e1e,elu,selu}f_cr. This tests the pass, not the
 * accuracy of the scalar reference. Includes ordered, unordered and swapped predicates and
 * thresholds at the edge of the range. Then time them.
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
extern float e1f(float x) __attribute__((const));
extern float e1ef(float x) __attribute__((const));
extern float eluf(float x) __attribute__((const));
extern float seluf(float x) __attribute__((const));

int k_e1_lt_1(float x)     { return e1f(x) < 1.0f; }
int k_e1_gt_05(float x)    { return e1f(x) > 0.5f; }
int k_e1_lt_0(float x)     { return e1f(x) < 0.0f; }
int k_e1_ult_1(float x)    { return !(e1f(x) >= 1.0f); }
int k_e1e_gt_05(float x)   { return e1ef(x) > 0.5f; }
int k_e1e_le_02(float x)   { return e1ef(x) <= 0.2f; }
int k_elu_gt_m05(float x)  { return eluf(x) > -0.5f; }
int k_elu_lt_m1(float x)   { return eluf(x) < -1.0f; }
int k_elu_lt_2(float x)    { return eluf(x) < 2.0f; }
int k_selu_gt_1(float x)   { return seluf(x) > 1.0f; }
int k_selu_lt_m2(float x)  { return seluf(x) < -2.0f; }
int k_selu_ge_swap(float x){ return -0.5f <= seluf(x); }

size_t bench_e1_lt_1(const float *in, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; ++i) c += (size_t)(e1f(in[i]) < 1.0f);
    return c;
}
size_t bench_e1e_gt_05(const float *in, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; ++i) c += (size_t)(e1ef(in[i]) > 0.5f);
    return c;
}
size_t bench_elu_gt_m05(const float *in, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; ++i) c += (size_t)(eluf(in[i]) > -0.5f);
    return c;
}
size_t bench_selu_gt_1(const float *in, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; ++i) c += (size_t)(seluf(in[i]) > 1.0f);
    return c;
}
#else
#include "../../kernels/x86_64/math_core_cr.h"

extern int k_e1_lt_1(float x);
extern int k_e1_gt_05(float x);
extern int k_e1_lt_0(float x);
extern int k_e1_ult_1(float x);
extern int k_e1e_gt_05(float x);
extern int k_e1e_le_02(float x);
extern int k_elu_gt_m05(float x);
extern int k_elu_lt_m1(float x);
extern int k_elu_lt_2(float x);
extern int k_selu_gt_1(float x);
extern int k_selu_lt_m2(float x);
extern int k_selu_ge_swap(float x);
extern size_t bench_e1_lt_1(const float *in, size_t n);
extern size_t bench_e1e_gt_05(const float *in, size_t n);
extern size_t bench_elu_gt_m05(const float *in, size_t n);
extern size_t bench_selu_gt_1(const float *in, size_t n);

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
        float e1 = as_if_e1f_cr(x);
        float ee = as_if_e1ef_cr(x);
        float el = as_if_eluf_cr(x);
        float se = as_if_seluf_cr(x);
        if (k_e1_lt_1(x)      != (e1 < 1.0f))      ++d;
        if (k_e1_gt_05(x)     != (e1 > 0.5f))      ++d;
        if (k_e1_lt_0(x)      != (e1 < 0.0f))      ++d;
        if (k_e1_ult_1(x)     != !(e1 >= 1.0f))    ++d;
        if (k_e1e_gt_05(x)    != (ee > 0.5f))      ++d;
        if (k_e1e_le_02(x)    != (ee <= 0.2f))     ++d;
        if (k_elu_gt_m05(x)   != (el > -0.5f))     ++d;
        if (k_elu_lt_m1(x)    != (el < -1.0f))     ++d;
        if (k_elu_lt_2(x)     != (el < 2.0f))      ++d;
        if (k_selu_gt_1(x)    != (se > 1.0f))      ++d;
        if (k_selu_lt_m2(x)   != (se < -2.0f))     ++d;
        if (k_selu_ge_swap(x) != (-0.5f <= se))    ++d;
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
    printf("expint-native: %llu / 51539607552 diffs (12 kernels x all 2^32, %.2f s) %s\n",
           (unsigned long long)diffs, sec, diffs == 0 ? "PASS" : "FAIL");
    if (diffs != 0) return 1;

    enum { N = 65536, REPS = 200 };
    float *buf_pos = (float *)aligned_alloc(64, N * sizeof(float));
    float *buf_sym = (float *)aligned_alloc(64, N * sizeof(float));
    uint32_t rng = 0x76767676u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) * (1.0f / 16777216.0f);
        buf_pos[i] = 0.05f + 10.0f * u;
        buf_sym[i] = -3.0f + 6.0f * u;
    }
    size_t sink = 0;
    uint64_t a0, a1, b0, b1;

    a0 = now_ns(); for (int r = 0; r < REPS; ++r) sink += bench_e1_lt_1(buf_pos, N); a1 = now_ns();
    b0 = now_ns(); for (int r = 0; r < 4; ++r) for (int i = 0; i < N; ++i) sink += (as_if_e1f_cr(buf_pos[i]) < 1.0f); b1 = now_ns();
    double e1_opt = (double)(a1 - a0) / ((double)REPS * N), e1_cr = (double)(b1 - b0) / (4.0 * N);

    a0 = now_ns(); for (int r = 0; r < REPS; ++r) sink += bench_e1e_gt_05(buf_pos, N); a1 = now_ns();
    b0 = now_ns(); for (int r = 0; r < 4; ++r) for (int i = 0; i < N; ++i) sink += (as_if_e1ef_cr(buf_pos[i]) > 0.5f); b1 = now_ns();
    double ee_opt = (double)(a1 - a0) / ((double)REPS * N), ee_cr = (double)(b1 - b0) / (4.0 * N);

    a0 = now_ns(); for (int r = 0; r < REPS; ++r) sink += bench_elu_gt_m05(buf_sym, N); a1 = now_ns();
    b0 = now_ns(); for (int r = 0; r < 4; ++r) for (int i = 0; i < N; ++i) sink += (as_if_eluf_cr(buf_sym[i]) > -0.5f); b1 = now_ns();
    double el_opt = (double)(a1 - a0) / ((double)REPS * N), el_cr = (double)(b1 - b0) / (4.0 * N);

    a0 = now_ns(); for (int r = 0; r < REPS; ++r) sink += bench_selu_gt_1(buf_sym, N); a1 = now_ns();
    b0 = now_ns(); for (int r = 0; r < 4; ++r) for (int i = 0; i < N; ++i) sink += (as_if_seluf_cr(buf_sym[i]) > 1.0f); b1 = now_ns();
    double se_opt = (double)(a1 - a0) / ((double)REPS * N), se_cr = (double)(b1 - b0) / (4.0 * N);

    printf("expint-bench: e1<1 %.4f vs %.4f ns/el (%.2fx) | e1e>0.5 %.4f vs %.4f ns/el (%.2fx) | elu>-0.5 %.4f vs %.4f ns/el (%.2fx) | selu>1 %.4f vs %.4f ns/el (%.2fx) (sink=%zu)\n",
           e1_opt, e1_cr, e1_cr / e1_opt,
           ee_opt, ee_cr, ee_cr / ee_opt,
           el_opt, el_cr, el_cr / el_opt,
           se_opt, se_cr, se_cr / se_opt, sink);
    free(buf_pos); free(buf_sym);
    return 0;
}
#endif
