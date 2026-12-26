/* Compare 12 predicates compiled with the pass `as-if-trigamma` (llvm/Trigamma.h) on every
 * binary32 input with the scalar as_if_{trigamma,logndtr,exprel,logerfc}f_cr. This tests
 * the pass, not the accuracy of the scalar reference. Includes ordered, unordered and
 * swapped predicates and constant folds.
 * A fixed sample checks array counts against local scalar predicates.
 */
#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include "sweep_domain.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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

static void *worker(void *vp) {
    SweepJob *j = vp;
    uint64_t next = j->start;
    uint64_t d = 0;
    for (uint64_t u = j->start; u < j->end; ++u) {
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
        if (!sweep_visit(&next, x))
            return NULL;
    }
    j->completed = next - j->start;
    j->errs = d;
    return NULL;
}

static void check_samples(void) {
    enum { N = 1 << 20 };
    static float in1[N];
    static float in2[N];
    uint32_t rng = 0x68686868u;
    for (size_t i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) * (1.0f / 16777216.0f);
        in1[i] = 0.05f + 6.0f * u;
        in2[i] = -4.0f + 8.0f * u;
    }

    size_t tg_lt_1 = 0, ln_lt_m1 = 0, er_gt_2 = 0, le_lt_m2 = 0;
    for (size_t i = 0; i < N; ++i) {
        tg_lt_1 += (size_t)(as_if_trigammaf_cr(in1[i]) < 1.0f);
        ln_lt_m1 += (size_t)(as_if_logndtrf_cr(in2[i]) < -1.0f);
        er_gt_2 += (size_t)(as_if_exprelf_cr(in2[i]) > 2.0f);
        le_lt_m2 += (size_t)(as_if_logerfcf_cr(in2[i]) < -2.0f);
    }
    sweep_count("bench_tg_lt_1", "as_if_trigammaf_cr",
                bench_tg_lt_1(in1, N), tg_lt_1, N);
    sweep_count("bench_ln_lt_m1", "as_if_logndtrf_cr",
                bench_ln_lt_m1(in2, N), ln_lt_m1, N);
    sweep_count("bench_er_gt_2", "as_if_exprelf_cr",
                bench_er_gt_2(in2, N), er_gt_2, N);
    sweep_count("bench_le_lt_m2", "as_if_logerfcf_cr",
                bench_le_lt_m2(in2, N), le_lt_m2, N);
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("trigamma-native", jobs, inputs, 12);
    return 0;
}

#endif
