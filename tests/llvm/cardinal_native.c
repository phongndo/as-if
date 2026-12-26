/* Check selected predicates on a 4096-point grid, then compare every
 * scalar predicate with the local reference on all binary32 encodings.
 */

#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include "sweep_domain.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#pragma STDC FP_CONTRACT OFF

#ifdef BUILD_KERNELS
extern float as_if_log1p_div_xf_cr(float x) __attribute__((const));
extern float as_if_tanh_over_xf_cr(float x) __attribute__((const));
extern float as_if_atan_over_xf_cr(float x) __attribute__((const));
extern float as_if_sinh_over_xf_cr(float x) __attribute__((const));

int opt_l1px_gt_05(float x)  { return as_if_log1p_div_xf_cr(x) > 0.5f; }
int opt_l1px_lt_1(float x)   { return as_if_log1p_div_xf_cr(x) < 1.0f; }
int opt_l1px_eq_1(float x)   { return as_if_log1p_div_xf_cr(x) == 1.0f; }
int opt_l1px_ugt_05(float x) { return !(as_if_log1p_div_xf_cr(x) <= 0.5f); }

int opt_thx_gt_05(float x)   { return as_if_tanh_over_xf_cr(x) > 0.5f; }
int opt_thx_lt_01(float x)   { return as_if_tanh_over_xf_cr(x) < 0.1f; }
int opt_thx_eq_1(float x)    { return as_if_tanh_over_xf_cr(x) == 1.0f; }
int opt_thx_gt_1(float x)    { return as_if_tanh_over_xf_cr(x) > 1.0f; }

int opt_atx_gt_05(float x)   { return as_if_atan_over_xf_cr(x) > 0.5f; }
int opt_atx_lt_02(float x)   { return as_if_atan_over_xf_cr(x) < 0.2f; }
int opt_atx_eq_1(float x)    { return as_if_atan_over_xf_cr(x) == 1.0f; }
int opt_atx_lt_0(float x)    { return as_if_atan_over_xf_cr(x) < 0.0f; }

int opt_shx_lt_2(float x)    { return as_if_sinh_over_xf_cr(x) < 2.0f; }
int opt_shx_gt_10(float x)   { return as_if_sinh_over_xf_cr(x) > 10.0f; }
int opt_shx_eq_1(float x)    { return as_if_sinh_over_xf_cr(x) == 1.0f; }
int opt_shx_lt_1(float x)    { return as_if_sinh_over_xf_cr(x) < 1.0f; }
#else
#include "../../kernels/x86_64/math_core_cr.h"

extern int opt_l1px_gt_05(float);
extern int opt_l1px_lt_1(float);
extern int opt_l1px_eq_1(float);
extern int opt_l1px_ugt_05(float);
extern int opt_thx_gt_05(float);
extern int opt_thx_lt_01(float);
extern int opt_thx_eq_1(float);
extern int opt_thx_gt_1(float);
extern int opt_atx_gt_05(float);
extern int opt_atx_lt_02(float);
extern int opt_atx_eq_1(float);
extern int opt_atx_lt_0(float);
extern int opt_shx_lt_2(float);
extern int opt_shx_gt_10(float);
extern int opt_shx_eq_1(float);
extern int opt_shx_lt_1(float);

static void *worker(void *vp) {
    SweepJob *j = vp;
    uint64_t next = j->start;
    uint64_t d = 0;
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float y0 = as_if_log1p_div_xf_cr(x);
        float y1 = as_if_tanh_over_xf_cr(x);
        float y2 = as_if_atan_over_xf_cr(x);
        float y3 = as_if_sinh_over_xf_cr(x);
        if (opt_l1px_gt_05(x)  != (y0 > 0.5f))    d++;
        if (opt_l1px_lt_1(x)   != (y0 < 1.0f))    d++;
        if (opt_l1px_eq_1(x)   != (y0 == 1.0f))   d++;
        if (opt_l1px_ugt_05(x) != !(y0 <= 0.5f))  d++;
        if (opt_thx_gt_05(x)   != (y1 > 0.5f))    d++;
        if (opt_thx_lt_01(x)   != (y1 < 0.1f))    d++;
        if (opt_thx_eq_1(x)    != (y1 == 1.0f))   d++;
        if (opt_thx_gt_1(x)    != (y1 > 1.0f))    d++;
        if (opt_atx_gt_05(x)   != (y2 > 0.5f))    d++;
        if (opt_atx_lt_02(x)   != (y2 < 0.2f))    d++;
        if (opt_atx_eq_1(x)    != (y2 == 1.0f))   d++;
        if (opt_atx_lt_0(x)    != (y2 < 0.0f))    d++;
        if (opt_shx_lt_2(x)    != (y3 < 2.0f))    d++;
        if (opt_shx_gt_10(x)   != (y3 > 10.0f))   d++;
        if (opt_shx_eq_1(x)    != (y3 == 1.0f))   d++;
        if (opt_shx_lt_1(x)    != (y3 < 1.0f))    d++;
        if (!sweep_visit(&next, x))
            return NULL;
    }
    j->completed = next - j->start;
    j->errs = d;
    return NULL;
}

static void check_samples(void) {
    enum { N = 4096 };
    for (int i = 0; i < N; ++i) {
        const float x0 = -0.9f + 8.0f * ((float)i / (float)(N - 1));
        const float x1 = -4.0f + 8.0f * ((float)i / (float)(N - 1));
        if (opt_l1px_gt_05(x0) != (as_if_log1p_div_xf_cr(x0) > 0.5f)) {
            fprintf(stderr, "opt_l1px_gt_05 vs as_if_log1p_div_xf_cr at sample %d x=%a\n", i, x0);
            exit(EXIT_FAILURE);
        }
        if (opt_thx_gt_05(x1) != (as_if_tanh_over_xf_cr(x1) > 0.5f)) {
            fprintf(stderr, "opt_thx_gt_05 vs as_if_tanh_over_xf_cr at sample %d x=%a\n", i, x1);
            exit(EXIT_FAILURE);
        }
        if (opt_atx_gt_05(x1) != (as_if_atan_over_xf_cr(x1) > 0.5f)) {
            fprintf(stderr, "opt_atx_gt_05 vs as_if_atan_over_xf_cr at sample %d x=%a\n", i, x1);
            exit(EXIT_FAILURE);
        }
        if (opt_shx_lt_2(x1) != (as_if_sinh_over_xf_cr(x1) < 2.0f)) {
            fprintf(stderr, "opt_shx_lt_2 vs as_if_sinh_over_xf_cr at sample %d x=%a\n", i, x1);
            exit(EXIT_FAILURE);
        }
    }
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("cardinal-native", jobs, inputs, 16);
    return 0;
}

#endif
