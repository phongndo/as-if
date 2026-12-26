/* Compare 10 predicates compiled with the pass `as-if-normcdf` (llvm/NormCdf.h) on every
 * binary32 input with the scalar as_if_normcdff_cr and as_if_erfcxf_cr. This tests the
 * pass, not the accuracy of the scalar reference. Includes the threshold 0.5f next to the
 * double-rounding inputs 0x33a06c99 and 0xb3206c99.
 * A fixed sample checks array counts against system libm expressions.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

extern float normcdff(float) __attribute__((const));
extern float erfcxf(float) __attribute__((const));

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_nc_gt_half(float x)    { return normcdff(x) >  0.5f; }
__attribute__((noinline)) int k_nc_lt_half(float x)    { return normcdff(x) <  0.5f; }
__attribute__((noinline)) int k_nc_eq_1(float x)       { return normcdff(x) == 1.0f; }
__attribute__((noinline)) int k_nc_gt_95(float x)      { return normcdff(x) >  0.95f; }
__attribute__((noinline)) int k_nc_not_le_05(float x)  { return !(normcdff(x) <= 0.05f); }
__attribute__((noinline)) int k_ex_lt_half(float x)    { return erfcxf(x) <  0.5f; }
__attribute__((noinline)) int k_ex_ge_1(float x)       { return erfcxf(x) >= 1.0f; }
__attribute__((noinline)) int k_ex_eq_inf(float x)     { return erfcxf(x) == __builtin_inff(); }
__attribute__((noinline)) int k_ex_lt_0(float x)       { return erfcxf(x) <  0.0f; }
__attribute__((noinline)) int k_ex_not_gt_half(float x){ return !(erfcxf(x) > 0.5f); }

__attribute__((noinline)) int k_bench_nc_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (normcdff(a[i]) > 0.95f); return c;
}
__attribute__((noinline)) int k_bench_ex_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (erfcxf(a[i]) < 0.5f); return c;
}

#else

#include "sweep_domain.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_nc_gt_half(float x);
extern int k_nc_lt_half(float x);
extern int k_nc_eq_1(float x);
extern int k_nc_gt_95(float x);
extern int k_nc_not_le_05(float x);
extern int k_ex_lt_half(float x);
extern int k_ex_ge_1(float x);
extern int k_ex_eq_inf(float x);
extern int k_ex_lt_0(float x);
extern int k_ex_not_gt_half(float x);
extern int k_bench_nc_asif(const float *a, int n);
extern int k_bench_ex_asif(const float *a, int n);

static void *worker(void *arg) {
    SweepJob *j = arg;
    uint64_t next = j->start;
    uint64_t errs = 0;
    const float pinf = __builtin_inff();
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x  = asif_mc_u2f((uint32_t)u);
        float nc = as_if_normcdff_cr(x);
        float ex = as_if_erfcxf_cr(x);
        int r0 = (nc >  0.5f),   g0 = k_nc_gt_half(x);
        int r1 = (nc <  0.5f),   g1 = k_nc_lt_half(x);
        int r2 = (nc == 1.0f),   g2 = k_nc_eq_1(x);
        int r3 = (nc >  0.95f),  g3 = k_nc_gt_95(x);
        int r4 = !(nc <= 0.05f), g4 = k_nc_not_le_05(x);
        int r5 = (ex <  0.5f),   g5 = k_ex_lt_half(x);
        int r6 = (ex >= 1.0f),   g6 = k_ex_ge_1(x);
        int r7 = (ex == pinf),   g7 = k_ex_eq_inf(x);
        int r8 = (ex <  0.0f),   g8 = k_ex_lt_0(x);
        int r9 = !(ex > 0.5f),   g9 = k_ex_not_gt_half(x);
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

static int count_nc_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += ((0.5f * erfcf(-a[i] * 0.7071067811865475f)) > 0.95f);
    return c;
}
static int count_ex_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += ((expf(a[i] * a[i]) * erfcf(a[i])) < 0.5f);
    return c;
}

static void check_samples(void) {
    enum { N = 1 << 20 };
    static float ax[N];
    uint32_t rng = 0x73d1a4b9u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) * (1.0f / 16777216.0f);
        ax[i] = -3.0f + 9.0f * u;
    }

    sweep_count("k_bench_nc_asif", "count_nc_libm",
                k_bench_nc_asif(ax, N), count_nc_libm(ax, N), N);
    sweep_count("k_bench_ex_asif", "count_ex_libm",
                k_bench_ex_asif(ax, N), count_ex_libm(ax, N), N);
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("normcdf-native", jobs, inputs, 10);
    return 0;
}

#endif
