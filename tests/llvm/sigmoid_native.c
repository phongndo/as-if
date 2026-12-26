/* Compare 8 predicates compiled with the pass `as-if-sigmoid` (llvm/Sigmoid.h) on every
 * binary32 input with their reference. This tests the pass, not the accuracy of the
 * reference. Covers the composite `1.0f / (1.0f + expf(-x))` including both plateaus, and
 * a separate as_if_sigmoidf_cr comparison.
 * A fixed sample checks array counts against system libm expressions.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

extern float sigmoidf_cr(float x) __attribute__((const));

__attribute__((noinline)) int k_sig_gt_half(float x)  { return (1.0f / (1.0f + expf(-x))) >  0.5f; }
__attribute__((noinline)) int k_sig_ge_08(float x)    { return (1.0f / (1.0f + expf(-x))) >= 0.8f; }
__attribute__((noinline)) int k_sig_lt_025(float x)   { return (1.0f / (1.0f + expf(-x))) <  0.25f; }
__attribute__((noinline)) int k_sig_le_01(float x)    { return (1.0f / (1.0f + expf(-x))) <= 0.1f; }
__attribute__((noinline)) int k_sig_eq_one(float x)   { return (1.0f / (1.0f + expf(-x))) == 1.0f; }
__attribute__((noinline)) int k_sig_eq_zero(float x)  { return (1.0f / (1.0f + expf(-x))) == 0.0f; }
__attribute__((noinline)) int k_sig_ne_half(float x)  { return (1.0f / (1.0f + expf(-x))) != 0.5f; }
__attribute__((noinline)) int k_sig_cr_ge_075(float x){ return sigmoidf_cr(x) >= 0.75f; }

__attribute__((noinline)) int k_bench_sig_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += ((1.0f / (1.0f + expf(-a[i]))) > 0.5f);
    return c;
}

__attribute__((noinline)) int k_bench_sig08_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += ((1.0f / (1.0f + expf(-a[i]))) >= 0.8f);
    return c;
}

#else

#include "sweep_domain.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_sig_gt_half(float x);
extern int k_sig_ge_08(float x);
extern int k_sig_lt_025(float x);
extern int k_sig_le_01(float x);
extern int k_sig_eq_one(float x);
extern int k_sig_eq_zero(float x);
extern int k_sig_ne_half(float x);
extern int k_sig_cr_ge_075(float x);
extern int k_bench_sig_asif(const float *a, int n);
extern int k_bench_sig08_asif(const float *a, int n);

/* Provide symbol in case anything wasn't folded (pass must eliminate all calls) */
float sigmoidf_cr(float x) { return as_if_sigmoidf_cr(x); }

static void *worker(void *arg) {
    SweepJob *j = arg;
    uint64_t next = j->start;
    uint64_t errs = 0;
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float sc = 1.0f / (1.0f + expf(-x));
        float sr = as_if_sigmoidf_cr(x);
        int r0 = (sc >  0.5f),  g0 = k_sig_gt_half(x);
        int r1 = (sc >= 0.8f),  g1 = k_sig_ge_08(x);
        int r2 = (sc <  0.25f), g2 = k_sig_lt_025(x);
        int r3 = (sc <= 0.1f),  g3 = k_sig_le_01(x);
        int r4 = (sc == 1.0f),  g4 = k_sig_eq_one(x);
        int r5 = (sc == 0.0f),  g5 = k_sig_eq_zero(x);
        int r6 = (sc != 0.5f),  g6 = k_sig_ne_half(x);
        int r7 = (sr >= 0.75f), g7 = k_sig_cr_ge_075(x);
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

static int count_sig_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += ((1.0f / (1.0f + expf(-a[i]))) > 0.5f);
    return c;
}

static int count_sig08_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += ((1.0f / (1.0f + expf(-a[i]))) >= 0.8f);
    return c;
}

static void check_samples(void) {
    enum { N = 1 << 18 };
    _Alignas(64) static float arr[N];
    uint32_t rng = 0xDEADBEEFu;
    for (int i = 0; i < N; ++i) {
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        int32_t sample;
        memcpy(&sample, &rng, sizeof(sample));
        arr[i] = (float)sample * (8.0f / 2147483648.0f);
    }

    sweep_count("k_bench_sig_asif", "count_sig_libm",
                k_bench_sig_asif(arr, N), count_sig_libm(arr, N), N);
    sweep_count("k_bench_sig08_asif", "count_sig08_libm",
                k_bench_sig08_asif(arr, N), count_sig08_libm(arr, N), N);
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("sigmoid-native", jobs, inputs, 8);
    return 0;
}

#endif
