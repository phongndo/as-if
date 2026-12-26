/* Compare 10 predicates compiled with the pass `as-if-sinh-cosh` (llvm/SinhCosh.h) on
 * every binary32 input with the scalar as_if_sinhf_cr and as_if_coshf_cr. This tests the
 * pass, not the accuracy of the scalar reference. Includes the coshf plateau at 1,
 * overflow for |x| >= 0x42b2d4fd, unordered predicates and the double-rounding threshold
 * 0x3a1285ff.
 * A fixed sample checks array counts against system libm expressions.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_sinh_lt_2(float x)      { return sinhf(x) <  2.0f; }
__attribute__((noinline)) int k_sinh_ge_trap(float x)   { return sinhf(x) >= 5.589424982e-4f; } /* 0x3a1285ff */
__attribute__((noinline)) int k_sinh_eq_inf(float x)    { return sinhf(x) == INFINITY; }
__attribute__((noinline)) int k_sinh_ne_0(float x)      { return sinhf(x) != 0.0f; } /* unordered UNE */
__attribute__((noinline)) int k_cosh_lt_2(float x)      { return coshf(x) <  2.0f; }
__attribute__((noinline)) int k_cosh_eq_1(float x)      { return coshf(x) == 1.0f; } /* 1.9B-float plateau */
__attribute__((noinline)) int k_cosh_eq_inf(float x)    { return coshf(x) == INFINITY; }
__attribute__((noinline)) int k_cosh_gt_10(float x)     { return coshf(x) >  10.0f; }
__attribute__((noinline)) int k_cosh_lt_1(float x)      { return coshf(x) <  1.0f; }
__attribute__((noinline)) int k_cosh_not_le_5(float x)  { return !(coshf(x) <= 5.0f); } /* unordered UGT */

__attribute__((noinline)) int k_bench_sinh_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (sinhf(a[i]) < 2.0f);
    return c;
}

__attribute__((noinline)) int k_bench_cosh_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (coshf(a[i]) < 2.0f);
    return c;
}

#else

#include "sweep_domain.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_sinh_lt_2(float x);
extern int k_sinh_ge_trap(float x);
extern int k_sinh_eq_inf(float x);
extern int k_sinh_ne_0(float x);
extern int k_cosh_lt_2(float x);
extern int k_cosh_eq_1(float x);
extern int k_cosh_eq_inf(float x);
extern int k_cosh_gt_10(float x);
extern int k_cosh_lt_1(float x);
extern int k_cosh_not_le_5(float x);
extern int k_bench_sinh_asif(const float *a, int n);
extern int k_bench_cosh_asif(const float *a, int n);

static void *worker(void *arg) {
    SweepJob *j = arg;
    uint64_t next = j->start;
    uint64_t errs = 0;
    const float trap = asif_mc_u2f(0x3a1285ffu);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float s = as_if_sinhf_cr(x);
        float c = as_if_coshf_cr(x);
        int r0 = (s <  2.0f),    g0 = k_sinh_lt_2(x);
        int r1 = (s >= trap),    g1 = k_sinh_ge_trap(x);
        int r2 = (s == INFINITY),g2 = k_sinh_eq_inf(x);
        int r3 = (s != 0.0f),    g3 = k_sinh_ne_0(x);
        int r4 = (c <  2.0f),    g4 = k_cosh_lt_2(x);
        int r5 = (c == 1.0f),    g5 = k_cosh_eq_1(x);
        int r6 = (c == INFINITY),g6 = k_cosh_eq_inf(x);
        int r7 = (c >  10.0f),   g7 = k_cosh_gt_10(x);
        int r8 = (c <  1.0f),    g8 = k_cosh_lt_1(x);
        int r9 = !(c <= 5.0f),   g9 = k_cosh_not_le_5(x);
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

static int count_sinh_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (sinhf(a[i]) < 2.0f);
    return c;
}

static int count_cosh_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (coshf(a[i]) < 2.0f);
    return c;
}

static void check_samples(void) {
    enum { N = 65536 };
    static float buf[N];
    uint32_t rng = 0x24681357u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        buf[i] = -6.0f + 12.0f * ((float)(rng >> 8) / 16777216.0f);
    }

    sweep_count("k_bench_sinh_asif", "count_sinh_libm",
                k_bench_sinh_asif(buf, N), count_sinh_libm(buf, N), N);
    sweep_count("k_bench_cosh_asif", "count_cosh_libm",
                k_bench_cosh_asif(buf, N), count_cosh_libm(buf, N), N);
}

int main(void) {
    if (asif_mc_f2u(5.589424982e-4f) != 0x3a1285ffu) {
        fprintf(stderr, "trap bit mismatch: 0x%08x\n", asif_mc_f2u(5.589424982e-4f));
        return 1;
    }

    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("sinhcosh-native", jobs, inputs, 10);
    return 0;
}

#endif
