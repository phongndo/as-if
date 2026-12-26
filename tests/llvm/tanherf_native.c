/* Compare 8 predicates compiled with the pass `as-if-tanh-erf` (llvm/TanhErf.h) on every
 * binary32 input with the scalar as_if_tanhf_cr and as_if_erff_cr. This tests the pass,
 * not the accuracy of the scalar reference. Includes the plateaus at 1, an unordered
 * predicate and negative thresholds.
 * A fixed sample checks array counts against system libm expressions.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_tanh_lt_half(float x)  { return tanhf(x) <  0.5f; }
__attribute__((noinline)) int k_tanh_eq_one(float x)   { return tanhf(x) == 1.0f; }
__attribute__((noinline)) int k_tanh_le_m075(float x)  { return tanhf(x) <= -0.75f; }
__attribute__((noinline)) int k_tanh_ge_zero(float x)  { return tanhf(x) >= 0.0f; }
__attribute__((noinline)) int k_erf_gt_095(float x)    { return erff(x)  >  0.95f; }
__attribute__((noinline)) int k_erf_eq_one(float x)    { return erff(x)  == 1.0f; }
__attribute__((noinline)) int k_erf_ne_zero(float x)   { return erff(x)  != 0.0f; }
__attribute__((noinline)) int k_erf_lt_m05(float x)    { return erff(x)  <  -0.5f; }

__attribute__((noinline)) int k_bench_tanh_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (tanhf(a[i]) < 0.5f);
    return c;
}

__attribute__((noinline)) int k_bench_erf_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (erff(a[i]) > 0.95f);
    return c;
}

#else

#include "sweep_domain.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_tanh_lt_half(float x);
extern int k_tanh_eq_one(float x);
extern int k_tanh_le_m075(float x);
extern int k_tanh_ge_zero(float x);
extern int k_erf_gt_095(float x);
extern int k_erf_eq_one(float x);
extern int k_erf_ne_zero(float x);
extern int k_erf_lt_m05(float x);
extern int k_bench_tanh_asif(const float *a, int n);
extern int k_bench_erf_asif(const float *a, int n);

static void *worker(void *arg) {
    SweepJob *j = arg;
    uint64_t next = j->start;
    uint64_t errs = 0;
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float th = as_if_tanhf_cr(x);
        float ef = as_if_erff_cr(x);
        int r0 = (th <  0.5f),   g0 = k_tanh_lt_half(x);
        int r1 = (th == 1.0f),   g1 = k_tanh_eq_one(x);
        int r2 = (th <= -0.75f), g2 = k_tanh_le_m075(x);
        int r3 = (th >= 0.0f),   g3 = k_tanh_ge_zero(x);
        int r4 = (ef >  0.95f),  g4 = k_erf_gt_095(x);
        int r5 = (ef == 1.0f),   g5 = k_erf_eq_one(x);
        int r6 = (ef != 0.0f),   g6 = k_erf_ne_zero(x);
        int r7 = (ef <  -0.5f),  g7 = k_erf_lt_m05(x);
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

static int count_tanh_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (tanhf(a[i]) < 0.5f);
    return c;
}

static int count_erf_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (erff(a[i]) > 0.95f);
    return c;
}

static void check_samples(void) {
    enum { N = 1 << 18 };
    _Alignas(64) static float arr[N];
    uint32_t rng = 0xCAFEBABEu;
    for (int i = 0; i < N; ++i) {
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        arr[i] = ((float)(rng & 0xffffffu) / 16777216.0f) * 8.0f - 4.0f;
    }

    sweep_count("k_bench_tanh_asif", "count_tanh_libm",
                k_bench_tanh_asif(arr, N), count_tanh_libm(arr, N), N);
    sweep_count("k_bench_erf_asif", "count_erf_libm",
                k_bench_erf_asif(arr, N), count_erf_libm(arr, N), N);
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("tanherf-native", jobs, inputs, 8);
    return 0;
}

#endif
