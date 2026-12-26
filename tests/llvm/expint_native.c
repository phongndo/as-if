/* Compare 12 predicates compiled with the pass `as-if-expint` (llvm/ExpInt.h) on every
 * binary32 input with the scalar as_if_{e1,e1e,elu,selu}f_cr. This tests the pass, not the
 * accuracy of the scalar reference. Includes ordered, unordered and swapped predicates and
 * thresholds at the edge of the range.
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

static void *worker(void *vp) {
    SweepJob *j = vp;
    uint64_t next = j->start;
    uint64_t d = 0;
    for (uint64_t u = j->start; u < j->end; ++u) {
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
        if (!sweep_visit(&next, x))
            return NULL;
    }
    j->completed = next - j->start;
    j->errs = d;
    return NULL;
}

static void check_samples(void) {
    enum { N = 65536 };
    _Alignas(64) static float buf_pos[N];
    _Alignas(64) static float buf_sym[N];
    uint32_t rng = 0x76767676u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) * (1.0f / 16777216.0f);
        buf_pos[i] = 0.05f + 10.0f * u;
        buf_sym[i] = -3.0f + 6.0f * u;
    }

    size_t e1_lt_1 = 0, e1e_gt_05 = 0, elu_gt_m05 = 0, selu_gt_1 = 0;
    for (size_t i = 0; i < N; ++i) {
        e1_lt_1 += (size_t)(as_if_e1f_cr(buf_pos[i]) < 1.0f);
        e1e_gt_05 += (size_t)(as_if_e1ef_cr(buf_pos[i]) > 0.5f);
        elu_gt_m05 += (size_t)(as_if_eluf_cr(buf_sym[i]) > -0.5f);
        selu_gt_1 += (size_t)(as_if_seluf_cr(buf_sym[i]) > 1.0f);
    }
    sweep_count("bench_e1_lt_1", "as_if_e1f_cr",
                bench_e1_lt_1(buf_pos, N), e1_lt_1, N);
    sweep_count("bench_e1e_gt_05", "as_if_e1ef_cr",
                bench_e1e_gt_05(buf_pos, N), e1e_gt_05, N);
    sweep_count("bench_elu_gt_m05", "as_if_eluf_cr",
                bench_elu_gt_m05(buf_sym, N), elu_gt_m05, N);
    sweep_count("bench_selu_gt_1", "as_if_seluf_cr",
                bench_selu_gt_1(buf_sym, N), selu_gt_1, N);
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("expint-native", jobs, inputs, 12);
    return 0;
}

#endif
