/* Compare 10 predicates compiled with the pass `as-if-acosh` (llvm/Acosh.h) on every
 * binary32 input with the scalar as_if_acoshf_cr. This tests the pass, not the accuracy of
 * the scalar reference. Includes the zero and infinity preimages, NaN below 1 and three
 * thresholds next to double-rounding inputs: 0x4254d1f9, 0x42845a89 and 0x422e4a21 (x =
 * 0x5e68984e).
 * A fixed sample checks array counts against system libm expressions.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_acosh_lt_2(float x)      { return acoshf(x) <  2.0f; }
__attribute__((noinline)) int k_acosh_le_2(float x)      { return acoshf(x) <= 2.0f; }
__attribute__((noinline)) int k_acosh_gt_0(float x)      { return acoshf(x) >  0.0f; }
__attribute__((noinline)) int k_acosh_eq_0(float x)      { return acoshf(x) == 0.0f; }
__attribute__((noinline)) int k_acosh_lt_0(float x)      { return acoshf(x) <  0.0f; }
__attribute__((noinline)) int k_acosh_eq_inf(float x)    { return acoshf(x) == INFINITY; }
__attribute__((noinline)) int k_acosh_not_le_2(float x)  { return !(acoshf(x) <= 2.0f); }
__attribute__((noinline)) int k_acosh_ge_trap1(float x)  { return acoshf(x) >= 53.20505142211914f; } /* 0x4254d1f9 */
__attribute__((noinline)) int k_acosh_ge_trap2(float x)  { return acoshf(x) >= 66.17682647705078f; } /* 0x42845a89 */
__attribute__((noinline)) int k_acosh_le_tmd(float x)    { return acoshf(x) <= 43.572391510009766f; } /* 0x422e4a21 */

__attribute__((noinline)) int k_bench_acosh_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (acoshf(a[i]) < 2.0f);
    return c;
}

__attribute__((noinline)) int k_bench_acosh_gt0_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (acoshf(a[i]) > 0.0f);
    return c;
}

#else

#include "sweep_domain.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_acosh_lt_2(float x);
extern int k_acosh_le_2(float x);
extern int k_acosh_gt_0(float x);
extern int k_acosh_eq_0(float x);
extern int k_acosh_lt_0(float x);
extern int k_acosh_eq_inf(float x);
extern int k_acosh_not_le_2(float x);
extern int k_acosh_ge_trap1(float x);
extern int k_acosh_ge_trap2(float x);
extern int k_acosh_le_tmd(float x);
extern int k_bench_acosh_asif(const float *a, int n);
extern int k_bench_acosh_gt0_asif(const float *a, int n);

static void *worker(void *arg) {
    SweepJob *j = arg;
    uint64_t next = j->start;
    uint64_t errs = 0;
    const float t1 = asif_mc_u2f(0x4254d1f9u);
    const float t2 = asif_mc_u2f(0x42845a89u);
    const float tm = asif_mc_u2f(0x422e4a21u);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float a = as_if_acoshf_cr(x);
        int r0 = (a <  2.0f),     g0 = k_acosh_lt_2(x);
        int r1 = (a <= 2.0f),     g1 = k_acosh_le_2(x);
        int r2 = (a >  0.0f),     g2 = k_acosh_gt_0(x);
        int r3 = (a == 0.0f),     g3 = k_acosh_eq_0(x);
        int r4 = (a <  0.0f),     g4 = k_acosh_lt_0(x);
        int r5 = (a == INFINITY), g5 = k_acosh_eq_inf(x);
        int r6 = !(a <= 2.0f),    g6 = k_acosh_not_le_2(x);
        int r7 = (a >= t1),       g7 = k_acosh_ge_trap1(x);
        int r8 = (a >= t2),       g8 = k_acosh_ge_trap2(x);
        int r9 = (a <= tm),       g9 = k_acosh_le_tmd(x);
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

static int count_acosh_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (acoshf(a[i]) < 2.0f);
    return c;
}

static int count_acosh_gt0_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (acoshf(a[i]) > 0.0f);
    return c;
}

static void check_samples(void) {
    enum { N = 65536 };
    static float buf[N];
    uint32_t rng = 0x13579BDFu;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) / 16777216.0f;
        buf[i] = 1.0f + 10.0f * u;
    }

    sweep_count("k_bench_acosh_asif", "count_acosh_libm",
                k_bench_acosh_asif(buf, N), count_acosh_libm(buf, N), N);
    const int gt0 = count_acosh_gt0_libm(buf, N);
    sweep_count("k_bench_acosh_gt0_asif", "count_acosh_gt0_libm",
                k_bench_acosh_gt0_asif(buf, N), gt0, N);

    // The fixed stream never reaches 1. Include the zero of acosh explicitly.
    sweep_count("count_acosh_gt0_libm", "sample x > 1", gt0, N, N);
    static const float edge[] = {1.0f, 2.0f, 4.0f};
    sweep_count("k_bench_acosh_gt0_asif", "acosh(1) = 0",
                k_bench_acosh_gt0_asif(edge, 3), 2, 3);
}

int main(void) {
    if (asif_mc_f2u(53.20505142211914f) != 0x4254d1f9u ||
        asif_mc_f2u(66.17682647705078f) != 0x42845a89u ||
        asif_mc_f2u(43.572391510009766f) != 0x422e4a21u) {
        fprintf(stderr, "trap constant bit mismatch!\n");
        return 1;
    }

    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("acosh-native", jobs, inputs, 10);
    return 0;
}

#endif
