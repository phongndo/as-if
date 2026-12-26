/* Compare 10 predicates compiled with the pass `as-if-logit` (llvm/Logit.h) on every
 * binary32 input with the scalar as_if_logitf_cr and as_if_log1mexpf_cr. This tests the
 * pass, not the accuracy of the scalar reference. Includes ordered, unordered and swapped
 * predicates and the domain edges.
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

static void *worker(void *vp) {
    SweepJob *j = vp;
    uint64_t next = j->start;
    uint64_t d = 0;
    for (uint64_t u = j->start; u < j->end; ++u) {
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
    uint32_t rng = 0x64646464u;
    for (size_t i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) * (1.0f / 16777216.0f);
        in1[i] = 0.01f + 0.98f * u;
        in2[i] = 0.05f + 5.0f * u;
    }

    size_t logit_lt_0 = 0, l1m_lt_m1 = 0;
    for (size_t i = 0; i < N; ++i) {
        logit_lt_0 += (size_t)(as_if_logitf_cr(in1[i]) < 0.0f);
        l1m_lt_m1 += (size_t)(as_if_log1mexpf_cr(in2[i]) < -1.0f);
    }
    sweep_count("bench_logit_lt_0", "as_if_logitf_cr",
                bench_logit_lt_0(in1, N), logit_lt_0, N);
    sweep_count("bench_l1m_lt_m1", "as_if_log1mexpf_cr",
                bench_l1m_lt_m1(in2, N), l1m_lt_m1, N);
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("logit-native", jobs, inputs, 10);
    return 0;
}

#endif
