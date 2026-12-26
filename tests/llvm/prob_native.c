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
extern float as_if_sigmoid_derivf_cr(float x) __attribute__((const));
extern float as_if_tanh_derivf_cr(float x) __attribute__((const));
extern float as_if_coshm1f_cr(float x) __attribute__((const));
extern float as_if_lorentz_gammaf_cr(float x) __attribute__((const));

int opt_sigd_gt_01(float x)  { return as_if_sigmoid_derivf_cr(x) > 0.1f; }
int opt_sigd_lt_005(float x) { return as_if_sigmoid_derivf_cr(x) < 0.05f; }
int opt_sigd_eq_025(float x) { return as_if_sigmoid_derivf_cr(x) == 0.25f; }
int opt_sigd_gt_025(float x) { return as_if_sigmoid_derivf_cr(x) > 0.25f; }

int opt_tanhd_gt_05(float x) { return as_if_tanh_derivf_cr(x) > 0.5f; }
int opt_tanhd_lt_01(float x) { return as_if_tanh_derivf_cr(x) < 0.1f; }
int opt_tanhd_eq_1(float x)  { return as_if_tanh_derivf_cr(x) == 1.0f; }
int opt_tanhd_gt_1(float x)  { return as_if_tanh_derivf_cr(x) > 1.0f; }

int opt_cm1_lt_1(float x)    { return as_if_coshm1f_cr(x) < 1.0f; }
int opt_cm1_gt_10(float x)   { return as_if_coshm1f_cr(x) > 10.0f; }
int opt_cm1_eq_0(float x)    { return as_if_coshm1f_cr(x) == 0.0f; }
int opt_cm1_lt_0(float x)    { return as_if_coshm1f_cr(x) < 0.0f; }

int opt_lor_gt_2(float x)    { return as_if_lorentz_gammaf_cr(x) > 2.0f; }
int opt_lor_lt_2(float x)    { return as_if_lorentz_gammaf_cr(x) < 2.0f; }
int opt_lor_ugt_2(float x)   { return !(as_if_lorentz_gammaf_cr(x) <= 2.0f); }
int opt_lor_lt_1(float x)    { return as_if_lorentz_gammaf_cr(x) < 1.0f; }
#else
#include "../../kernels/x86_64/math_core_cr.h"

extern int opt_sigd_gt_01(float);
extern int opt_sigd_lt_005(float);
extern int opt_sigd_eq_025(float);
extern int opt_sigd_gt_025(float);
extern int opt_tanhd_gt_05(float);
extern int opt_tanhd_lt_01(float);
extern int opt_tanhd_eq_1(float);
extern int opt_tanhd_gt_1(float);
extern int opt_cm1_lt_1(float);
extern int opt_cm1_gt_10(float);
extern int opt_cm1_eq_0(float);
extern int opt_cm1_lt_0(float);
extern int opt_lor_gt_2(float);
extern int opt_lor_lt_2(float);
extern int opt_lor_ugt_2(float);
extern int opt_lor_lt_1(float);

static void *worker(void *vp) {
    SweepJob *j = vp;
    uint64_t next = j->start;
    uint64_t d = 0;
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float y0 = as_if_sigmoid_derivf_cr(x);
        float y1 = as_if_tanh_derivf_cr(x);
        float y2 = as_if_coshm1f_cr(x);
        float y3 = as_if_lorentz_gammaf_cr(x);
        if (opt_sigd_gt_01(x)  != (y0 > 0.1f))   d++;
        if (opt_sigd_lt_005(x) != (y0 < 0.05f))  d++;
        if (opt_sigd_eq_025(x) != (y0 == 0.25f)) d++;
        if (opt_sigd_gt_025(x) != (y0 > 0.25f))  d++;
        if (opt_tanhd_gt_05(x) != (y1 > 0.5f))   d++;
        if (opt_tanhd_lt_01(x) != (y1 < 0.1f))   d++;
        if (opt_tanhd_eq_1(x)  != (y1 == 1.0f))  d++;
        if (opt_tanhd_gt_1(x)  != (y1 > 1.0f))   d++;
        if (opt_cm1_lt_1(x)    != (y2 < 1.0f))   d++;
        if (opt_cm1_gt_10(x)   != (y2 > 10.0f))  d++;
        if (opt_cm1_eq_0(x)    != (y2 == 0.0f))  d++;
        if (opt_cm1_lt_0(x)    != (y2 < 0.0f))   d++;
        if (opt_lor_gt_2(x)    != (y3 > 2.0f))   d++;
        if (opt_lor_lt_2(x)    != (y3 < 2.0f))   d++;
        if (opt_lor_ugt_2(x)   != !(y3 <= 2.0f)) d++;
        if (opt_lor_lt_1(x)    != (y3 < 1.0f))   d++;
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
        const float x0 = -4.0f + 8.0f * ((float)i / (float)(N - 1));
        const float x1 = -0.95f + 1.9f * ((float)i / (float)(N - 1));
        if (opt_sigd_gt_01(x0) != (as_if_sigmoid_derivf_cr(x0) > 0.1f)) {
            fprintf(stderr, "opt_sigd_gt_01 vs as_if_sigmoid_derivf_cr at sample %d x=%a\n", i, x0);
            exit(EXIT_FAILURE);
        }
        if (opt_tanhd_gt_05(x0) != (as_if_tanh_derivf_cr(x0) > 0.5f)) {
            fprintf(stderr, "opt_tanhd_gt_05 vs as_if_tanh_derivf_cr at sample %d x=%a\n", i, x0);
            exit(EXIT_FAILURE);
        }
        if (opt_cm1_lt_1(x0) != (as_if_coshm1f_cr(x0) < 1.0f)) {
            fprintf(stderr, "opt_cm1_lt_1 vs as_if_coshm1f_cr at sample %d x=%a\n", i, x0);
            exit(EXIT_FAILURE);
        }
        if (opt_lor_gt_2(x1) != (as_if_lorentz_gammaf_cr(x1) > 2.0f)) {
            fprintf(stderr, "opt_lor_gt_2 vs as_if_lorentz_gammaf_cr at sample %d x=%a\n", i, x1);
            exit(EXIT_FAILURE);
        }
    }
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("prob-native", jobs, inputs, 16);
    return 0;
}

#endif
