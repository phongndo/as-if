/* Compare 10 predicates compiled with the pass `as-if-bessel-i` (llvm/BesselI.h) on every
 * binary32 input with the scalar as_if_{i0,i1,i0e}f_cr. This tests the pass, not the
 * accuracy of the scalar reference. Covers cyl_bessel_i0f, cyl_bessel_i1f and
 * cyl_bessel_i0ef, including constant folds outside the range.
 * A fixed sample checks array counts against local scalar predicates.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

extern float cyl_bessel_i0f(float) __attribute__((const));
extern float cyl_bessel_i1f(float) __attribute__((const));
extern float cyl_bessel_i0ef(float) __attribute__((const));

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_i0_lt_2(float x)       { return cyl_bessel_i0f(x) <  2.0f; }
__attribute__((noinline)) int k_i0_le_1(float x)       { return cyl_bessel_i0f(x) <= 1.0f; }
__attribute__((noinline)) int k_i0_lt_half(float x)    { return cyl_bessel_i0f(x) <  0.5f; }
__attribute__((noinline)) int k_i0_gt_10(float x)      { return cyl_bessel_i0f(x) > 10.0f; }
__attribute__((noinline)) int k_i1_lt_1p5(float x)     { return cyl_bessel_i1f(x) <  1.5f; }
__attribute__((noinline)) int k_i1_gt_neg1(float x)    { return cyl_bessel_i1f(x) > -1.0f; }
__attribute__((noinline)) int k_i1_le_0(float x)       { return cyl_bessel_i1f(x) <= 0.0f; }
__attribute__((noinline)) int k_i0e_lt_half(float x)   { return cyl_bessel_i0ef(x) <  0.5f; }
__attribute__((noinline)) int k_i0e_gt_0p25(float x)   { return cyl_bessel_i0ef(x) >  0.25f; }
__attribute__((noinline)) int k_i0e_not_ge_half(float x){ return !(cyl_bessel_i0ef(x) >= 0.5f); }

__attribute__((noinline)) int k_bench_i0_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (cyl_bessel_i0f(a[i]) < 2.0f); return c;
}
__attribute__((noinline)) int k_bench_i0e_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (cyl_bessel_i0ef(a[i]) < 0.5f); return c;
}

#else

#include "sweep_domain.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_i0_lt_2(float x);
extern int k_i0_le_1(float x);
extern int k_i0_lt_half(float x);
extern int k_i0_gt_10(float x);
extern int k_i1_lt_1p5(float x);
extern int k_i1_gt_neg1(float x);
extern int k_i1_le_0(float x);
extern int k_i0e_lt_half(float x);
extern int k_i0e_gt_0p25(float x);
extern int k_i0e_not_ge_half(float x);
extern int k_bench_i0_asif(const float *a, int n);
extern int k_bench_i0e_asif(const float *a, int n);

static void *worker(void *arg) {
    SweepJob *j = arg;
    uint64_t next = j->start;
    uint64_t errs = 0;
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x   = asif_mc_u2f((uint32_t)u);
        float v0  = as_if_i0f_cr(x);
        float v1  = as_if_i1f_cr(x);
        float v0e = as_if_i0ef_cr(x);
        int r0 = (v0  <  2.0f),   g0 = k_i0_lt_2(x);
        int r1 = (v0  <= 1.0f),   g1 = k_i0_le_1(x);
        int r2 = (v0  <  0.5f),   g2 = k_i0_lt_half(x);
        int r3 = (v0  > 10.0f),   g3 = k_i0_gt_10(x);
        int r4 = (v1  <  1.5f),   g4 = k_i1_lt_1p5(x);
        int r5 = (v1  > -1.0f),   g5 = k_i1_gt_neg1(x);
        int r6 = (v1  <= 0.0f),   g6 = k_i1_le_0(x);
        int r7 = (v0e <  0.5f),   g7 = k_i0e_lt_half(x);
        int r8 = (v0e >  0.25f),  g8 = k_i0e_gt_0p25(x);
        int r9 = !(v0e >= 0.5f),  g9 = k_i0e_not_ge_half(x);
        if (r0 != g0 || r1 != g1 || r2 != g2 || r3 != g3 || r4 != g4 ||
            r5 != g5 || r6 != g6 || r7 != g7 || r8 != g8 || r9 != g9) {
            if (errs == 0) {
                j->first_u = (uint32_t)u;
                j->first_k = (r0!=g0)?0:(r1!=g1)?1:(r2!=g2)?2:(r3!=g3)?3:(r4!=g4)?4:
                             (r5!=g5)?5:(r6!=g6)?6:(r7!=g7)?7:(r8!=g8)?8:9;
            }
            ++errs;
        }
        if (!sweep_visit(&next, x))
            return NULL;
    }
    j->completed = next - j->start;
    j->errs = errs;
    return NULL;
}

static int count_i0_cr(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (as_if_i0f_cr(a[i]) < 2.0f); return c;
}
static int count_i0e_cr(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (as_if_i0ef_cr(a[i]) < 0.5f); return c;
}

static void check_samples(void) {
    enum { N = 1048576 };
    _Alignas(64) static float buf[N];
    uint32_t rng = 0xbebe5511u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        buf[i] = -6.0f + (12.0f * (float)(rng >> 8) / 16777216.0f);
    }

    sweep_count("k_bench_i0_asif", "count_i0_cr",
                k_bench_i0_asif(buf, N), count_i0_cr(buf, N), N);
    sweep_count("k_bench_i0e_asif", "count_i0e_cr",
                k_bench_i0e_asif(buf, N), count_i0e_cr(buf, N), N);
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("besseli-native", jobs, inputs, 10);
    return 0;
}

#endif
