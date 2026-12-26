/* Compare 10 predicates compiled with the pass `as-if-exp10-log10` (llvm/Exp10Log10.h) on
 * every binary32 input with the scalar as_if_exp10f_cr and as_if_log10f_cr. This tests the
 * pass, not the accuracy of the scalar reference. Includes log10f at both zeros, the
 * exp10f underflow plateau and the threshold 0xc1e99d23 next to the double-rounding input
 * 0x0efeee7a.
 * A fixed sample checks array counts against system libm expressions.
 */

#define _POSIX_C_SOURCE 200809L
#define _GNU_SOURCE

#include <math.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_exp10_lt_100(float x)   { return __builtin_exp10f(x) <  100.0f; }
__attribute__((noinline)) int k_exp10_eq_0(float x)     { return __builtin_exp10f(x) == 0.0f; }
__attribute__((noinline)) int k_exp10_lt_0(float x)     { return __builtin_exp10f(x) <  0.0f; }
__attribute__((noinline)) int k_exp10_eq_inf(float x)   { return __builtin_exp10f(x) == INFINITY; }
__attribute__((noinline)) int k_log10_lt_2(float x)     { return log10f(x) <  2.0f; }
__attribute__((noinline)) int k_log10_eq_ninf(float x)  { return log10f(x) == -INFINITY; }
__attribute__((noinline)) int k_log10_gt_ninf(float x)  { return log10f(x) >  -INFINITY; }
__attribute__((noinline)) int k_log10_eq_pinf(float x)  { return log10f(x) == INFINITY; }
__attribute__((noinline)) int k_log10_ge_trap(float x)  { return log10f(x) >= -29.20172691345215f; } /* 0xc1e99d23! */
__attribute__((noinline)) int k_log10_not_le_1(float x) { return !(log10f(x) <= 1.0f); }

__attribute__((noinline)) int k_bench_exp10_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (__builtin_exp10f(a[i]) < 100.0f);
    return c;
}

__attribute__((noinline)) int k_bench_log10_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (log10f(a[i]) < 2.0f);
    return c;
}

#else

#include "sweep_domain.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_exp10_lt_100(float x);
extern int k_exp10_eq_0(float x);
extern int k_exp10_lt_0(float x);
extern int k_exp10_eq_inf(float x);
extern int k_log10_lt_2(float x);
extern int k_log10_eq_ninf(float x);
extern int k_log10_gt_ninf(float x);
extern int k_log10_eq_pinf(float x);
extern int k_log10_ge_trap(float x);
extern int k_log10_not_le_1(float x);
extern int k_bench_exp10_asif(const float *a, int n);
extern int k_bench_log10_asif(const float *a, int n);

static void *worker(void *arg) {
    SweepJob *j = arg;
    uint64_t next = j->start;
    uint64_t errs = 0;
    const float trap = asif_mc_u2f(0xc1e99d23u);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float e = as_if_exp10f_cr(x);
        float l = as_if_log10f_cr(x);
        int r0 = (e <  100.0f),    g0 = k_exp10_lt_100(x);
        int r1 = (e == 0.0f),      g1 = k_exp10_eq_0(x);
        int r2 = (e <  0.0f),      g2 = k_exp10_lt_0(x);
        int r3 = (e == INFINITY),  g3 = k_exp10_eq_inf(x);
        int r4 = (l <  2.0f),      g4 = k_log10_lt_2(x);
        int r5 = (l == -INFINITY), g5 = k_log10_eq_ninf(x);
        int r6 = (l >  -INFINITY), g6 = k_log10_gt_ninf(x);
        int r7 = (l == INFINITY),  g7 = k_log10_eq_pinf(x);
        int r8 = (l >= trap),      g8 = k_log10_ge_trap(x);
        int r9 = !(l <= 1.0f),     g9 = k_log10_not_le_1(x);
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

static int count_exp10_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (exp10f(a[i]) < 100.0f);
    return c;
}

static int count_log10_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (log10f(a[i]) < 2.0f);
    return c;
}

static void check_samples(void) {
    enum { N = 65536 };
    static float buf_e[N];
    static float buf_l[N];
    uint32_t rng = 0x3579BDF1u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) / 16777216.0f;
        buf_e[i] = -10.0f + 20.0f * u;
        buf_l[i] = 0.01f + 200.0f * u;
    }

    sweep_count("k_bench_exp10_asif", "count_exp10_libm",
                k_bench_exp10_asif(buf_e, N), count_exp10_libm(buf_e, N), N);
    sweep_count("k_bench_log10_asif", "count_log10_libm",
                k_bench_log10_asif(buf_l, N), count_log10_libm(buf_l, N), N);
}

int main(void) {
    if (asif_mc_f2u(-29.20172691345215f) != 0xc1e99d23u) {
        fprintf(stderr, "trap bit mismatch: 0x%08x\n", asif_mc_f2u(-29.20172691345215f));
        return 1;
    }

    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("exp10log10-native", jobs, inputs, 10);
    return 0;
}

#endif
