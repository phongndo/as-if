/* Compare 10 predicates compiled with the pass `as-if-exp10m1-log10p1`
 * (llvm/Exp10m1Log10p1.h) on every binary32 input with the scalar as_if_exp10m1f_cr and
 * as_if_log10p1f_cr. This tests the pass, not the accuracy of the scalar reference.
 * Includes the thresholds 0x59c64405 (x = 0x417d7f60) and 0xafb64ccf (x = 0xb051e173) next
 * to double-rounding inputs.
 * A fixed sample checks array counts against system libm expressions.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

extern float exp10m1f(float) __attribute__((const));
extern float log10p1f(float) __attribute__((const));

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_exp10m1_lt_9(float x)     { return exp10m1f(x) <  9.0f; }
__attribute__((noinline)) int k_exp10m1_eq_m1(float x)    { return exp10m1f(x) == -1.0f; }
__attribute__((noinline)) int k_exp10m1_lt_m1(float x)    { return exp10m1f(x) <  -1.0f; }
__attribute__((noinline)) int k_exp10m1_le_trap(float x)  { return exp10m1f(x) <= 0x1.8c880ap+52f; } /* 0x59c64405 */
__attribute__((noinline)) int k_exp10m1_eq_inf(float x)   { return exp10m1f(x) == INFINITY; }
__attribute__((noinline)) int k_log10p1_lt_1(float x)     { return log10p1f(x) <  1.0f; }
__attribute__((noinline)) int k_log10p1_eq_ninf(float x)  { return log10p1f(x) == -INFINITY; }
__attribute__((noinline)) int k_log10p1_eq_pinf(float x)  { return log10p1f(x) == INFINITY; }
__attribute__((noinline)) int k_log10p1_ge_trap(float x)  { return log10p1f(x) >= -0x1.6c999ep-32f; } /* 0xafb64ccf */
__attribute__((noinline)) int k_log10p1_not_le_1(float x) { return !(log10p1f(x) <= 1.0f); }

__attribute__((noinline)) int k_bench_exp10m1_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (exp10m1f(a[i]) < 9.0f);
    return c;
}

__attribute__((noinline)) int k_bench_log10p1_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (log10p1f(a[i]) < 1.0f);
    return c;
}

#else

#include "sweep_domain.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_exp10m1_lt_9(float x);
extern int k_exp10m1_eq_m1(float x);
extern int k_exp10m1_lt_m1(float x);
extern int k_exp10m1_le_trap(float x);
extern int k_exp10m1_eq_inf(float x);
extern int k_log10p1_lt_1(float x);
extern int k_log10p1_eq_ninf(float x);
extern int k_log10p1_eq_pinf(float x);
extern int k_log10p1_ge_trap(float x);
extern int k_log10p1_not_le_1(float x);
extern int k_bench_exp10m1_asif(const float *a, int n);
extern int k_bench_log10p1_asif(const float *a, int n);

static void *worker(void *arg) {
    SweepJob *j = arg;
    uint64_t next = j->start;
    uint64_t errs = 0;
    const float etrap = asif_mc_u2f(0x59c64405u);
    const float ltrap = asif_mc_u2f(0xafb64ccfu);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float e = as_if_exp10m1f_cr(x);
        float l = as_if_log10p1f_cr(x);
        int r0 = (e <  9.0f),      g0 = k_exp10m1_lt_9(x);
        int r1 = (e == -1.0f),     g1 = k_exp10m1_eq_m1(x);
        int r2 = (e <  -1.0f),     g2 = k_exp10m1_lt_m1(x);
        int r3 = (e <= etrap),     g3 = k_exp10m1_le_trap(x);
        int r4 = (e == INFINITY),  g4 = k_exp10m1_eq_inf(x);
        int r5 = (l <  1.0f),      g5 = k_log10p1_lt_1(x);
        int r6 = (l == -INFINITY), g6 = k_log10p1_eq_ninf(x);
        int r7 = (l == INFINITY),  g7 = k_log10p1_eq_pinf(x);
        int r8 = (l >= ltrap),     g8 = k_log10p1_ge_trap(x);
        int r9 = !(l <= 1.0f),     g9 = k_log10p1_not_le_1(x);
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

static int count_exp10m1_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (exp10m1f(a[i]) < 9.0f);
    return c;
}

static int count_log10p1_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (log10p1f(a[i]) < 1.0f);
    return c;
}

static void check_samples(void) {
    enum { N = 1 << 20 };
    static float ae[N];
    static float al[N];
    uint32_t rng = 0x5c3e91b7u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) * (1.0f / 16777216.0f);
        ae[i] = -10.0f + 20.0f * u;
        al[i] = -0.99f + 20.0f * u;
    }

    sweep_count("k_bench_exp10m1_asif", "count_exp10m1_libm",
                k_bench_exp10m1_asif(ae, N), count_exp10m1_libm(ae, N), N);
    sweep_count("k_bench_log10p1_asif", "count_log10p1_libm",
                k_bench_log10p1_asif(al, N), count_log10p1_libm(al, N), N);
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("exp10m1log10p1-native", jobs, inputs, 10);
    return 0;
}

#endif
