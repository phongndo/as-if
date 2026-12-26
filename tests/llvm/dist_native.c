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
extern float as_if_norm_pdf_f_cr(float x) __attribute__((const));
extern float as_if_log_norm_pdf_f_cr(float x) __attribute__((const));
extern float as_if_cauchy_cdff_cr(float x) __attribute__((const));
extern float as_if_cauchy_pdff_cr(float x) __attribute__((const));

int opt_npdf_gt_01(float x)   { return as_if_norm_pdf_f_cr(x) > 0.1f; }
int opt_npdf_lt_005(float x)  { return as_if_norm_pdf_f_cr(x) < 0.05f; }
int opt_npdf_gt_05(float x)   { return as_if_norm_pdf_f_cr(x) > 0.5f; }
int opt_npdf_ugt_01(float x)  { return !(as_if_norm_pdf_f_cr(x) <= 0.1f); }

int opt_lnpdf_gt_m2(float x)  { return as_if_log_norm_pdf_f_cr(x) > -2.0f; }
int opt_lnpdf_lt_m5(float x)  { return as_if_log_norm_pdf_f_cr(x) < -5.0f; }
int opt_lnpdf_gt_0(float x)   { return as_if_log_norm_pdf_f_cr(x) > 0.0f; }
int opt_lnpdf_eq_max(float x) { return as_if_log_norm_pdf_f_cr(x) == -0.9189385f; }

int opt_ccdf_lt_075(float x)  { return as_if_cauchy_cdff_cr(x) < 0.75f; }
int opt_ccdf_gt_025(float x)  { return as_if_cauchy_cdff_cr(x) > 0.25f; }
int opt_ccdf_eq_05(float x)   { return as_if_cauchy_cdff_cr(x) == 0.5f; }
int opt_ccdf_gt_1(float x)    { return as_if_cauchy_cdff_cr(x) > 1.0f; }

int opt_cpdf_gt_01(float x)   { return as_if_cauchy_pdff_cr(x) > 0.1f; }
int opt_cpdf_lt_005(float x)  { return as_if_cauchy_pdff_cr(x) < 0.05f; }
int opt_cpdf_lt_0(float x)    { return as_if_cauchy_pdff_cr(x) < 0.0f; }
int opt_cpdf_ugt_01(float x)  { return !(as_if_cauchy_pdff_cr(x) <= 0.1f); }
#else
#include "../../kernels/x86_64/math_core_cr.h"

extern int opt_npdf_gt_01(float);
extern int opt_npdf_lt_005(float);
extern int opt_npdf_gt_05(float);
extern int opt_npdf_ugt_01(float);
extern int opt_lnpdf_gt_m2(float);
extern int opt_lnpdf_lt_m5(float);
extern int opt_lnpdf_gt_0(float);
extern int opt_lnpdf_eq_max(float);
extern int opt_ccdf_lt_075(float);
extern int opt_ccdf_gt_025(float);
extern int opt_ccdf_eq_05(float);
extern int opt_ccdf_gt_1(float);
extern int opt_cpdf_gt_01(float);
extern int opt_cpdf_lt_005(float);
extern int opt_cpdf_lt_0(float);
extern int opt_cpdf_ugt_01(float);

static void *worker(void *vp) {
    SweepJob *j = vp;
    uint64_t next = j->start;
    uint64_t d = 0;
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float y0 = as_if_norm_pdf_f_cr(x);
        float y1 = as_if_log_norm_pdf_f_cr(x);
        float y2 = as_if_cauchy_cdff_cr(x);
        float y3 = as_if_cauchy_pdff_cr(x);
        if (opt_npdf_gt_01(x)   != (y0 > 0.1f))        d++;
        if (opt_npdf_lt_005(x)  != (y0 < 0.05f))       d++;
        if (opt_npdf_gt_05(x)   != (y0 > 0.5f))        d++;
        if (opt_npdf_ugt_01(x)  != !(y0 <= 0.1f))      d++;
        if (opt_lnpdf_gt_m2(x)  != (y1 > -2.0f))       d++;
        if (opt_lnpdf_lt_m5(x)  != (y1 < -5.0f))       d++;
        if (opt_lnpdf_gt_0(x)   != (y1 > 0.0f))        d++;
        if (opt_lnpdf_eq_max(x) != (y1 == -0.9189385f)) d++;
        if (opt_ccdf_lt_075(x)  != (y2 < 0.75f))       d++;
        if (opt_ccdf_gt_025(x)  != (y2 > 0.25f))       d++;
        if (opt_ccdf_eq_05(x)   != (y2 == 0.5f))       d++;
        if (opt_ccdf_gt_1(x)    != (y2 > 1.0f))        d++;
        if (opt_cpdf_gt_01(x)   != (y3 > 0.1f))        d++;
        if (opt_cpdf_lt_005(x)  != (y3 < 0.05f))       d++;
        if (opt_cpdf_lt_0(x)    != (y3 < 0.0f))        d++;
        if (opt_cpdf_ugt_01(x)  != !(y3 <= 0.1f))      d++;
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
        const float x = -4.0f + 8.0f * ((float)i / (float)(N - 1));
        if (opt_npdf_gt_01(x) != (as_if_norm_pdf_f_cr(x) > 0.1f)) {
            fprintf(stderr, "opt_npdf_gt_01 vs as_if_norm_pdf_f_cr at sample %d x=%a\n", i, x);
            exit(EXIT_FAILURE);
        }
        if (opt_lnpdf_gt_m2(x) != (as_if_log_norm_pdf_f_cr(x) > -2.0f)) {
            fprintf(stderr, "opt_lnpdf_gt_m2 vs as_if_log_norm_pdf_f_cr at sample %d x=%a\n", i, x);
            exit(EXIT_FAILURE);
        }
        if (opt_ccdf_lt_075(x) != (as_if_cauchy_cdff_cr(x) < 0.75f)) {
            fprintf(stderr, "opt_ccdf_lt_075 vs as_if_cauchy_cdff_cr at sample %d x=%a\n", i, x);
            exit(EXIT_FAILURE);
        }
        if (opt_cpdf_gt_01(x) != (as_if_cauchy_pdff_cr(x) > 0.1f)) {
            fprintf(stderr, "opt_cpdf_gt_01 vs as_if_cauchy_pdff_cr at sample %d x=%a\n", i, x);
            exit(EXIT_FAILURE);
        }
    }
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("dist-native", jobs, inputs, 16);
    return 0;
}

#endif
