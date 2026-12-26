/* Compare 10 predicates compiled with the pass `as-if-asinh-atanh` (llvm/AsinhAtanh.h) on
 * every binary32 input with the scalar as_if_asinhf_cr and as_if_atanhf_cr. This tests the
 * pass, not the accuracy of the scalar reference. Includes the threshold 0x418f034b next
 * to a double-rounding input, the poles of atanhf, unordered predicates and NaN for |x| >
 * 1.
 * A fixed sample checks array counts against system libm expressions.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_asinh_lt_2(float x)      { return asinhf(x) <  2.0f; }
__attribute__((noinline)) int k_asinh_ge_trap(float x)   { return asinhf(x) >= 17.87660789489746f; } /* 0x418f034b */
__attribute__((noinline)) int k_asinh_eq_inf(float x)    { return asinhf(x) == INFINITY; }
__attribute__((noinline)) int k_asinh_ne_0(float x)      { return asinhf(x) != 0.0f; } /* unordered UNE */
__attribute__((noinline)) int k_atanh_lt_2(float x)      { return atanhf(x) <  2.0f; }
__attribute__((noinline)) int k_atanh_eq_pinf(float x)   { return atanhf(x) == INFINITY; }
__attribute__((noinline)) int k_atanh_eq_ninf(float x)   { return atanhf(x) == -INFINITY; }
__attribute__((noinline)) int k_atanh_lt_pinf(float x)   { return atanhf(x) <  INFINITY; }
__attribute__((noinline)) int k_atanh_gt_half(float x)   { return atanhf(x) >  0.5f; }
__attribute__((noinline)) int k_atanh_not_le_1(float x)  { return !(atanhf(x) <= 1.0f); } /* unordered UGT */

__attribute__((noinline)) int k_bench_asinh_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (asinhf(a[i]) < 2.0f);
    return c;
}

__attribute__((noinline)) int k_bench_atanh_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (atanhf(a[i]) < 2.0f);
    return c;
}

#else

#include "sweep_domain.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_asinh_lt_2(float x);
extern int k_asinh_ge_trap(float x);
extern int k_asinh_eq_inf(float x);
extern int k_asinh_ne_0(float x);
extern int k_atanh_lt_2(float x);
extern int k_atanh_eq_pinf(float x);
extern int k_atanh_eq_ninf(float x);
extern int k_atanh_lt_pinf(float x);
extern int k_atanh_gt_half(float x);
extern int k_atanh_not_le_1(float x);
extern int k_bench_asinh_asif(const float *a, int n);
extern int k_bench_atanh_asif(const float *a, int n);

static void *worker(void *arg) {
    SweepJob *j = arg;
    uint64_t next = j->start;
    uint64_t errs = 0;
    const float trap = asif_mc_u2f(0x418f034bu);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float a = as_if_asinhf_cr(x);
        float t = as_if_atanhf_cr(x);
        int r0 = (a <  2.0f),     g0 = k_asinh_lt_2(x);
        int r1 = (a >= trap),     g1 = k_asinh_ge_trap(x);
        int r2 = (a == INFINITY), g2 = k_asinh_eq_inf(x);
        int r3 = (a != 0.0f),     g3 = k_asinh_ne_0(x);
        int r4 = (t <  2.0f),     g4 = k_atanh_lt_2(x);
        int r5 = (t == INFINITY), g5 = k_atanh_eq_pinf(x);
        int r6 = (t == -INFINITY),g6 = k_atanh_eq_ninf(x);
        int r7 = (t <  INFINITY), g7 = k_atanh_lt_pinf(x);
        int r8 = (t >  0.5f),     g8 = k_atanh_gt_half(x);
        int r9 = !(t <= 1.0f),    g9 = k_atanh_not_le_1(x);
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

static int count_asinh_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (asinhf(a[i]) < 2.0f);
    return c;
}

static int count_atanh_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (atanhf(a[i]) < 2.0f);
    return c;
}

static void check_samples(void) {
    enum { N = 65536 };
    static float buf_a[N];
    static float buf_t[N];
    uint32_t rng = 0x13579BDFu;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) / 16777216.0f;
        buf_a[i] = -10.0f + 20.0f * u;
        buf_t[i] = -0.99f + 1.98f * u;
    }

    sweep_count("k_bench_asinh_asif", "count_asinh_libm",
                k_bench_asinh_asif(buf_a, N), count_asinh_libm(buf_a, N), N);
    sweep_count("k_bench_atanh_asif", "count_atanh_libm",
                k_bench_atanh_asif(buf_t, N), count_atanh_libm(buf_t, N), N);
}

int main(void) {
    if (asif_mc_f2u(17.87660789489746f) != 0x418f034bu) {
        fprintf(stderr, "trap bit mismatch: 0x%08x\n", asif_mc_f2u(17.87660789489746f));
        return 1;
    }

    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("asinhatanh-native", jobs, inputs, 10);
    return 0;
}

#endif
