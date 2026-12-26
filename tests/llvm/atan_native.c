/* Compare 8 predicates compiled with the pass `as-if-atan` (llvm/Atan.h) on every binary32
 * input with the scalar as_if_atanf_cr. This tests the pass, not the accuracy of the
 * scalar reference. Includes the +-pi/2 plateaus and negative thresholds.
 * A fixed sample checks array counts against system libm expressions.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_atan_lt_1(float x)     { return atanf(x) <  1.0f; }
__attribute__((noinline)) int k_atan_ge_pi4(float x)   { return atanf(x) >= 0.78539818525314331055f; }
__attribute__((noinline)) int k_atan_eq_pi2(float x)   { return atanf(x) == 1.57079637050628662109f; }
__attribute__((noinline)) int k_atan_eq_mpi2(float x)  { return atanf(x) == -1.57079637050628662109f; }
__attribute__((noinline)) int k_atan_le_m05(float x)   { return atanf(x) <= -0.5f; }
__attribute__((noinline)) int k_atan_gt_0(float x)     { return atanf(x) >  0.0f; }
__attribute__((noinline)) int k_atan_ne_0(float x)     { return atanf(x) != 0.0f; }
__attribute__((noinline)) int k_atan_gt_2(float x)     { return atanf(x) >  2.0f; }

__attribute__((noinline)) int k_bench_atan_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (atanf(a[i]) < 1.0f);
    return c;
}

__attribute__((noinline)) int k_bench_atan_pi2_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (atanf(a[i]) == 1.57079637050628662109f);
    return c;
}

#else

#include "sweep_domain.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_atan_lt_1(float x);
extern int k_atan_ge_pi4(float x);
extern int k_atan_eq_pi2(float x);
extern int k_atan_eq_mpi2(float x);
extern int k_atan_le_m05(float x);
extern int k_atan_gt_0(float x);
extern int k_atan_ne_0(float x);
extern int k_atan_gt_2(float x);
extern int k_bench_atan_asif(const float *a, int n);
extern int k_bench_atan_pi2_asif(const float *a, int n);

static void *worker(void *arg) {
    SweepJob *j = arg;
    uint64_t next = j->start;
    uint64_t errs = 0;
    const float pi4 = asif_mc_u2f(0x3f490fdbu);
    const float pi2 = asif_mc_u2f(0x3fc90fdbu);
    const float mpi2 = asif_mc_u2f(0xbfc90fdbu);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float a = as_if_atanf_cr(x);
        int r0 = (a <  1.0f), g0 = k_atan_lt_1(x);
        int r1 = (a >= pi4),  g1 = k_atan_ge_pi4(x);
        int r2 = (a == pi2),  g2 = k_atan_eq_pi2(x);
        int r3 = (a == mpi2), g3 = k_atan_eq_mpi2(x);
        int r4 = (a <= -0.5f),g4 = k_atan_le_m05(x);
        int r5 = (a >  0.0f), g5 = k_atan_gt_0(x);
        int r6 = (a != 0.0f), g6 = k_atan_ne_0(x);
        int r7 = (a >  2.0f), g7 = k_atan_gt_2(x);
        if ((r0 != g0) | (r1 != g1) | (r2 != g2) | (r3 != g3) |
            (r4 != g4) | (r5 != g5) | (r6 != g6) | (r7 != g7)) {
            if (errs == 0) {
                j->first_u = (uint32_t)u;
                j->first_k = (r0!=g0)?0:(r1!=g1)?1:(r2!=g2)?2:(r3!=g3)?3:(r4!=g4)?4:(r5!=g5)?5:(r6!=g6)?6:7;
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

static int count_atan_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (atanf(a[i]) < 1.0f);
    return c;
}

static int count_atan_pi2_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (atanf(a[i]) == 1.57079637050628662109f);
    return c;
}

static void check_samples(void) {
    enum { N = 1 << 18 };
    _Alignas(64) static float arr[N];
    uint32_t rng = 0x12345678u;
    for (int i = 0; i < N; ++i) {
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        int32_t sample;
        memcpy(&sample, &rng, sizeof(sample));
        arr[i] = (float)sample * (10.0f / 2147483648.0f);
    }

    sweep_count("k_bench_atan_asif", "count_atan_libm",
                k_bench_atan_asif(arr, N), count_atan_libm(arr, N), N);
    const int pi2 = count_atan_pi2_libm(arr, N);
    sweep_count("k_bench_atan_pi2_asif", "count_atan_pi2_libm",
                k_bench_atan_pi2_asif(arr, N), pi2, N);

    // The sample stays in [-10, 10]. Test both plateaus and zero as well.
    sweep_count("count_atan_pi2_libm", "no sample plateau", pi2, 0, N);
    static const float plateau[] = {-0x1p30f, 0.0f, 0x1p30f};
    sweep_count("k_bench_atan_pi2_asif", "positive plateau",
                k_bench_atan_pi2_asif(plateau, 3), 1, 3);
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("atan-native", jobs, inputs, 8);
    return 0;
}

#endif
