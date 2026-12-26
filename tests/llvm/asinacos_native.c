/* Compare 10 predicates compiled with the pass `as-if-asin-acos` (llvm/AsinAcos.h) on
 * every binary32 input with the scalar as_if_asinf_cr and as_if_acosf_cr. This tests the
 * pass, not the accuracy of the scalar reference. Includes ordered and unordered
 * predicates, NaN for |x| > 1, both zeros and the thresholds 0x3fc90fdb and 0x3fc907b5
 * next to double-rounding inputs.
 * A fixed sample checks array counts against system libm expressions.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_asin_lt_1(float x)      { return asinf(x) <  1.0f; }
__attribute__((noinline)) int k_asin_le_0(float x)      { return asinf(x) <= 0.0f; }
__attribute__((noinline)) int k_asin_ge_05(float x)     { return asinf(x) >= 0.5f; }
__attribute__((noinline)) int k_asin_eq_pi2(float x)    { return asinf(x) == 1.57079637050628662109f; }
__attribute__((noinline)) int k_asin_ne_0(float x)      { return asinf(x) != 0.0f; } /* unordered UNE */
__attribute__((noinline)) int k_acos_lt_1(float x)      { return acosf(x) <  1.0f; }
__attribute__((noinline)) int k_acos_ge_pi2(float x)    { return acosf(x) >= 1.57079637050628662109f; } /* trap #1 */
__attribute__((noinline)) int k_acos_eq_trap2(float x)  { return acosf(x) == 1.570547700f; } /* 0x3fc907b5 trap #2 */
__attribute__((noinline)) int k_acos_gt_2(float x)      { return acosf(x) >  2.0f; }
__attribute__((noinline)) int k_acos_not_le_1(float x)  { return !(acosf(x) <= 1.0f); } /* unordered UGT */

__attribute__((noinline)) int k_bench_asin_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (asinf(a[i]) < 1.0f);
    return c;
}

__attribute__((noinline)) int k_bench_acos_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (acosf(a[i]) < 1.0f);
    return c;
}

#else

#include "sweep_domain.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_asin_lt_1(float x);
extern int k_asin_le_0(float x);
extern int k_asin_ge_05(float x);
extern int k_asin_eq_pi2(float x);
extern int k_asin_ne_0(float x);
extern int k_acos_lt_1(float x);
extern int k_acos_ge_pi2(float x);
extern int k_acos_eq_trap2(float x);
extern int k_acos_gt_2(float x);
extern int k_acos_not_le_1(float x);
extern int k_bench_asin_asif(const float *a, int n);
extern int k_bench_acos_asif(const float *a, int n);

static void *worker(void *arg) {
    SweepJob *j = arg;
    uint64_t next = j->start;
    uint64_t errs = 0;
    const float pi2   = asif_mc_u2f(0x3fc90fdbu);
    const float trap2 = asif_mc_u2f(0x3fc907b5u);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float a = as_if_asinf_cr(x);
        float c = as_if_acosf_cr(x);
        int r0 = (a <  1.0f),   g0 = k_asin_lt_1(x);
        int r1 = (a <= 0.0f),   g1 = k_asin_le_0(x);
        int r2 = (a >= 0.5f),   g2 = k_asin_ge_05(x);
        int r3 = (a == pi2),    g3 = k_asin_eq_pi2(x);
        int r4 = (a != 0.0f),   g4 = k_asin_ne_0(x);
        int r5 = (c <  1.0f),   g5 = k_acos_lt_1(x);
        int r6 = (c >= pi2),    g6 = k_acos_ge_pi2(x);
        int r7 = (c == trap2),  g7 = k_acos_eq_trap2(x);
        int r8 = (c >  2.0f),   g8 = k_acos_gt_2(x);
        int r9 = !(c <= 1.0f),  g9 = k_acos_not_le_1(x);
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

static int count_asin_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (asinf(a[i]) < 1.0f);
    return c;
}

static int count_acos_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (acosf(a[i]) < 1.0f);
    return c;
}

static void check_samples(void) {
    enum { N = 65536 };
    static float buf[N];
    uint32_t rng = 0x12345678u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        buf[i] = -1.2f + 2.4f * ((float)(rng >> 8) / 16777216.0f);
    }

    sweep_count("k_bench_asin_asif", "count_asin_libm",
                k_bench_asin_asif(buf, N), count_asin_libm(buf, N), N);
    sweep_count("k_bench_acos_asif", "count_acos_libm",
                k_bench_acos_asif(buf, N), count_acos_libm(buf, N), N);
}

int main(void) {
    /* Confirm 1.570547700f matches exact 0x3fc907b5u bit pattern */
    if (asif_mc_f2u(1.570547700f) != 0x3fc907b5u) {
        fprintf(stderr, "trap2 bit mismatch: 0x%08x\n", asif_mc_f2u(1.570547700f));
        return 1;
    }

    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("asinacos-native", jobs, inputs, 10);
    return 0;
}

#endif
