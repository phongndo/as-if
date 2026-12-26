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
extern float as_if_invsoftplusf_cr(float x) __attribute__((const));
extern float as_if_exp_neg_sqf_cr(float x) __attribute__((const));
extern float as_if_logcoshf_cr(float x) __attribute__((const));

int opt_isp_lt_0(float x)   { return as_if_invsoftplusf_cr(x) < 0.0f; }
int opt_isp_gt_2(float x)   { return as_if_invsoftplusf_cr(x) > 2.0f; }
int opt_isp_eq_ninf(float x){ return as_if_invsoftplusf_cr(x) == -INFINITY; }
int opt_isp_ult_0(float x)  { return !(as_if_invsoftplusf_cr(x) >= 0.0f); }

int opt_ens_gt_05(float x)  { return as_if_exp_neg_sqf_cr(x) > 0.5f; }
int opt_ens_lt_01(float x)  { return as_if_exp_neg_sqf_cr(x) < 0.1f; }
int opt_ens_eq_1(float x)   { return as_if_exp_neg_sqf_cr(x) == 1.0f; }
int opt_ens_gt_1(float x)   { return as_if_exp_neg_sqf_cr(x) > 1.0f; }

int opt_lc_lt_1(float x)    { return as_if_logcoshf_cr(x) < 1.0f; }
int opt_lc_gt_5(float x)    { return as_if_logcoshf_cr(x) > 5.0f; }
int opt_lc_eq_0(float x)    { return as_if_logcoshf_cr(x) == 0.0f; }
int opt_lc_lt_0(float x)    { return as_if_logcoshf_cr(x) < 0.0f; }
#else
#include "../../kernels/x86_64/math_core_cr.h"

extern int opt_isp_lt_0(float);
extern int opt_isp_gt_2(float);
extern int opt_isp_eq_ninf(float);
extern int opt_isp_ult_0(float);
extern int opt_ens_gt_05(float);
extern int opt_ens_lt_01(float);
extern int opt_ens_eq_1(float);
extern int opt_ens_gt_1(float);
extern int opt_lc_lt_1(float);
extern int opt_lc_gt_5(float);
extern int opt_lc_eq_0(float);
extern int opt_lc_lt_0(float);

static void *worker(void *vp) {
    SweepJob *j = vp;
    uint64_t next = j->start;
    uint64_t d = 0;
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float y0 = as_if_invsoftplusf_cr(x);
        float y1 = as_if_exp_neg_sqf_cr(x);
        float y2 = as_if_logcoshf_cr(x);
        if (opt_isp_lt_0(x)    != (y0 < 0.0f))      d++;
        if (opt_isp_gt_2(x)    != (y0 > 2.0f))      d++;
        if (opt_isp_eq_ninf(x) != (y0 == -INFINITY)) d++;
        if (opt_isp_ult_0(x)   != !(y0 >= 0.0f))    d++;
        if (opt_ens_gt_05(x)   != (y1 > 0.5f))      d++;
        if (opt_ens_lt_01(x)   != (y1 < 0.1f))      d++;
        if (opt_ens_eq_1(x)    != (y1 == 1.0f))     d++;
        if (opt_ens_gt_1(x)    != (y1 > 1.0f))      d++;
        if (opt_lc_lt_1(x)     != (y2 < 1.0f))      d++;
        if (opt_lc_gt_5(x)     != (y2 > 5.0f))      d++;
        if (opt_lc_eq_0(x)     != (y2 == 0.0f))     d++;
        if (opt_lc_lt_0(x)     != (y2 < 0.0f))      d++;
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
        const float x0 = 0.05f + 8.0f * ((float)i / (float)(N - 1));
        const float x1 = -4.0f + 8.0f * ((float)i / (float)(N - 1));
        if (opt_isp_lt_0(x0) != (as_if_invsoftplusf_cr(x0) < 0.0f)) {
            fprintf(stderr, "opt_isp_lt_0 vs as_if_invsoftplusf_cr at sample %d x=%a\n", i, x0);
            exit(EXIT_FAILURE);
        }
        if (opt_ens_gt_05(x1) != (as_if_exp_neg_sqf_cr(x1) > 0.5f)) {
            fprintf(stderr, "opt_ens_gt_05 vs as_if_exp_neg_sqf_cr at sample %d x=%a\n", i, x1);
            exit(EXIT_FAILURE);
        }
        if (opt_lc_lt_1(x1) != (as_if_logcoshf_cr(x1) < 1.0f)) {
            fprintf(stderr, "opt_lc_lt_1 vs as_if_logcoshf_cr at sample %d x=%a\n", i, x1);
            exit(EXIT_FAILURE);
        }
    }
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("gaussian-native", jobs, inputs, 12);
    return 0;
}

#endif
