/* Compare 12 predicates compiled with the pass `as-if-lambertw` (llvm/LambertW.h) on every
 * binary32 input with the scalar as_if_{lambert_w0,cloglog,invcloglog,softsign}f_cr. This
 * tests the pass, not the accuracy of the scalar reference. Includes ordered, unordered
 * and swapped predicates and thresholds at the edge of the range.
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

static void *worker(void *vp) {
    SweepJob *j = vp;
    uint64_t next = j->start;
    uint64_t d = 0;
    for (uint64_t u = j->start; u < j->end; ++u) {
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
        if (!sweep_visit(&next, x))
            return NULL;
    }
    j->completed = next - j->start;
    j->errs = d;
    return NULL;
}

static void check_samples(void) {
    enum { N = 65536 };
    _Alignas(64) static float buf[N];
    uint32_t rng = 0x72727272u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        buf[i] = 0.05f + 0.90f * ((float)(rng >> 8) * (1.0f / 16777216.0f));
    }

    size_t lw_lt_1 = 0, cl_lt_0 = 0, ic_gt_05 = 0, ss_lt_05 = 0;
    for (size_t i = 0; i < N; ++i) {
        lw_lt_1 += (size_t)(as_if_lambert_w0f_cr(buf[i]) < 1.0f);
        cl_lt_0 += (size_t)(as_if_cloglogf_cr(buf[i]) < 0.0f);
        ic_gt_05 += (size_t)(as_if_invcloglogf_cr(buf[i]) > 0.5f);
        ss_lt_05 += (size_t)(as_if_softsignf_cr(buf[i]) < 0.5f);
    }
    sweep_count("bench_lw_lt_1", "as_if_lambert_w0f_cr",
                bench_lw_lt_1(buf, N), lw_lt_1, N);
    sweep_count("bench_cl_lt_0", "as_if_cloglogf_cr",
                bench_cl_lt_0(buf, N), cl_lt_0, N);
    sweep_count("bench_ic_gt_05", "as_if_invcloglogf_cr",
                bench_ic_gt_05(buf, N), ic_gt_05, N);
    sweep_count("bench_ss_lt_05", "as_if_softsignf_cr",
                bench_ss_lt_05(buf, N), ss_lt_05, N);

    // These three predicates hold on the whole sample inside (0, 1).
    // Straddle the real cuts e, log(log(2)) and 1 well away from rounding ties.
    sweep_count("as_if_lambert_w0f_cr", "sample W0 < 1", lw_lt_1, N, N);
    sweep_count("as_if_invcloglogf_cr", "sample invcloglog > 0.5", ic_gt_05, N, N);
    sweep_count("as_if_softsignf_cr", "sample softsign < 0.5", ss_lt_05, N, N);
    static const float nonnegative[] = {0.0f, 0.5f, 2.0f, 4.0f, 8.0f};
    static const float varied[] = {-2.0f, 0.0f, 2.0f, 4.0f, 8.0f};
    sweep_count("bench_lw_lt_1", "x < e", bench_lw_lt_1(nonnegative, 5), 3, 5);
    sweep_count("bench_ic_gt_05", "x > log(log(2))", bench_ic_gt_05(varied, 5), 4, 5);
    sweep_count("bench_ss_lt_05", "x < 1", bench_ss_lt_05(nonnegative, 5), 2, 5);
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("lambertw-native", jobs, inputs, 12);
    return 0;
}

#endif
