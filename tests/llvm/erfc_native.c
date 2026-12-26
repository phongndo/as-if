/* Compare 10 predicates compiled with the pass `as-if-erfc` (llvm/Erfc.h) on every
 * binary32 input with the scalar as_if_erfcf_cr. This tests the pass, not the accuracy of
 * the scalar reference. Includes both plateaus, thresholds outside the range, a subnormal
 * threshold, unordered predicates and the threshold 0x3f800085 next to the double-rounding
 * input 0xb76c9f62.
 * A fixed sample checks array counts against system libm expressions.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_erfc_lt_005(float x)   { return erfcf(x) <  0.05f; }
__attribute__((noinline)) int k_erfc_le_1(float x)     { return erfcf(x) <= 1.0f; }
__attribute__((noinline)) int k_erfc_eq_2(float x)     { return erfcf(x) == 2.0f; }
__attribute__((noinline)) int k_erfc_eq_0(float x)     { return erfcf(x) == 0.0f; }
__attribute__((noinline)) int k_erfc_lt_0(float x)     { return erfcf(x) <  0.0f; }
__attribute__((noinline)) int k_erfc_gt_2(float x)     { return erfcf(x) >  2.0f; }
__attribute__((noinline)) int k_erfc_lt_sub(float x)   { return erfcf(x) <  1e-40f; }
__attribute__((noinline)) int k_erfc_not_le_05(float x){ return !(erfcf(x) <= 0.5f); }
__attribute__((noinline)) int k_erfc_le_trap(float x)  { return erfcf(x) <= 1.0000158548355103f; } /* 0x3f800085 */
__attribute__((noinline)) int k_erfc_ne_1(float x)     { return erfcf(x) != 1.0f; }

__attribute__((noinline)) int k_bench_erfc_pval_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (erfcf(a[i]) < 0.05f);
    return c;
}

__attribute__((noinline)) int k_bench_erfc_sub_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (erfcf(a[i]) < 1e-40f);
    return c;
}

#else

#include "sweep_domain.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_erfc_lt_005(float x);
extern int k_erfc_le_1(float x);
extern int k_erfc_eq_2(float x);
extern int k_erfc_eq_0(float x);
extern int k_erfc_lt_0(float x);
extern int k_erfc_gt_2(float x);
extern int k_erfc_lt_sub(float x);
extern int k_erfc_not_le_05(float x);
extern int k_erfc_le_trap(float x);
extern int k_erfc_ne_1(float x);
extern int k_bench_erfc_pval_asif(const float *a, int n);
extern int k_bench_erfc_sub_asif(const float *a, int n);

static void *worker(void *arg) {
    SweepJob *j = arg;
    uint64_t next = j->start;
    uint64_t errs = 0;
    const float trap = asif_mc_u2f(0x3f800085u);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float e = as_if_erfcf_cr(x);
        int r0 = (e <  0.05f),  g0 = k_erfc_lt_005(x);
        int r1 = (e <= 1.0f),   g1 = k_erfc_le_1(x);
        int r2 = (e == 2.0f),   g2 = k_erfc_eq_2(x);
        int r3 = (e == 0.0f),   g3 = k_erfc_eq_0(x);
        int r4 = (e <  0.0f),   g4 = k_erfc_lt_0(x);
        int r5 = (e >  2.0f),   g5 = k_erfc_gt_2(x);
        int r6 = (e <  1e-40f), g6 = k_erfc_lt_sub(x);
        int r7 = !(e <= 0.5f),  g7 = k_erfc_not_le_05(x);
        int r8 = (e <= trap),   g8 = k_erfc_le_trap(x);
        int r9 = (e != 1.0f),   g9 = k_erfc_ne_1(x);
        if (r0 != g0 || r1 != g1 || r2 != g2 || r3 != g3 || r4 != g4 ||
            r5 != g5 || r6 != g6 || r7 != g7 || r8 != g8 || r9 != g9) {
            if (errs == 0) {
                j->first_u = (uint32_t)u;
                j->first_k = (r0 != g0) ? 0 : (r1 != g1) ? 1 : (r2 != g2) ? 2 :
                             (r3 != g3) ? 3 : (r4 != g4) ? 4 : (r5 != g5) ? 5 :
                             (r6 != g6) ? 6 : (r7 != g7) ? 7 : (r8 != g8) ? 8 : 9;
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

static int count_erfc_pval_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (erfcf(a[i]) < 0.05f);
    return c;
}

static int count_erfc_sub_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (erfcf(a[i]) < 1e-40f);
    return c;
}

static void check_samples(void) {
    enum { N = 65536 };
    static float buf[N];
    uint32_t rng = 0x2468ACE1u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) / 16777216.0f;
        buf[i] = -3.0f + 13.0f * u;
    }

    sweep_count("k_bench_erfc_pval_asif", "count_erfc_pval_libm",
                k_bench_erfc_pval_asif(buf, N), count_erfc_pval_libm(buf, N), N);
    sweep_count("k_bench_erfc_sub_asif", "count_erfc_sub_libm",
                k_bench_erfc_sub_asif(buf, N), count_erfc_sub_libm(buf, N), N);
}

int main(void) {
    if (asif_mc_f2u(1.0000158548355103f) != 0x3f800085u) {
        fprintf(stderr, "trap bit mismatch: 0x%08x\n", asif_mc_f2u(1.0000158548355103f));
        return 1;
    }

    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("erfc-native", jobs, inputs, 10);
    return 0;
}

#endif
