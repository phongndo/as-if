/* Compare 10 predicates compiled with the pass `as-if-lgamma` (llvm/Lgamma.h) on every
 * binary32 input with the scalar as_if_lgammaf_cr. This tests the pass, not the accuracy
 * of the scalar reference. Covers lgammaf(fabsf(x)) and lgammaf(x*x), a threshold below
 * the minimum, the pole, negative zero and unordered predicates.
 * A fixed sample checks array counts against local scalar predicates.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

extern float lgammaf(float) __attribute__((const));

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_lg_lt_2(float x)       { return lgammaf(fabsf(x)) <  2.0f; }
__attribute__((noinline)) int k_lg_le_0(float x)       { return lgammaf(fabsf(x)) <= 0.0f; }
__attribute__((noinline)) int k_lg_lt_neg05(float x)   { return lgammaf(fabsf(x)) < -0.5f; }
__attribute__((noinline)) int k_lg_gt_1(float x)       { return lgammaf(fabsf(x)) >  1.0f; }
__attribute__((noinline)) int k_lg_ge_0(float x)       { return lgammaf(fabsf(x)) >= 0.0f; }
__attribute__((noinline)) int k_lg_eq_0(float x)       { return lgammaf(fabsf(x)) == 0.0f; }
__attribute__((noinline)) int k_lg_eq_pinf(float x)    { return lgammaf(fabsf(x)) == __builtin_inff(); }
__attribute__((noinline)) int k_lg_ne_0(float x)       { return lgammaf(fabsf(x)) != 0.0f; }
__attribute__((noinline)) int k_lg_not_ge_half(float x){ return !(lgammaf(fabsf(x)) >= 0.5f); }
__attribute__((noinline)) int k_lg_sq_lt_1(float x)    { return lgammaf(x * x) < 1.0f; }

__attribute__((noinline)) int k_bench_lg_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (lgammaf(fabsf(a[i])) < 2.0f); return c;
}

#else

#include "sweep_domain.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_lg_lt_2(float x);
extern int k_lg_le_0(float x);
extern int k_lg_lt_neg05(float x);
extern int k_lg_gt_1(float x);
extern int k_lg_ge_0(float x);
extern int k_lg_eq_0(float x);
extern int k_lg_eq_pinf(float x);
extern int k_lg_ne_0(float x);
extern int k_lg_not_ge_half(float x);
extern int k_lg_sq_lt_1(float x);
extern int k_bench_lg_asif(const float *a, int n);

static void *worker(void *arg) {
    SweepJob *j = arg;
    uint64_t next = j->start;
    uint64_t errs = 0;
    const float pinf = __builtin_inff();
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x  = asif_mc_u2f((uint32_t)u);
        float lg = as_if_lgammaf_cr(fabsf(x));
        float ls = as_if_lgammaf_cr(x * x);
        int r0 = (lg <  2.0f),   g0 = k_lg_lt_2(x);
        int r1 = (lg <= 0.0f),   g1 = k_lg_le_0(x);
        int r2 = (lg < -0.5f),   g2 = k_lg_lt_neg05(x);
        int r3 = (lg >  1.0f),   g3 = k_lg_gt_1(x);
        int r4 = (lg >= 0.0f),   g4 = k_lg_ge_0(x);
        int r5 = (lg == 0.0f),   g5 = k_lg_eq_0(x);
        int r6 = (lg == pinf),   g6 = k_lg_eq_pinf(x);
        int r7 = (lg != 0.0f),   g7 = k_lg_ne_0(x);
        int r8 = !(lg >= 0.5f),  g8 = k_lg_not_ge_half(x);
        int r9 = (ls <  1.0f),   g9 = k_lg_sq_lt_1(x);
        if (r0 != g0 || r1 != g1 || r2 != g2 || r3 != g3 || r4 != g4 ||
            r5 != g5 || r6 != g6 || r7 != g7 || r8 != g8 || r9 != g9) {
            if (errs == 0) {
                j->first_u = (uint32_t)u;
                j->first_k = (r0!=g0)?0:(r1!=g1)?1:(r2!=g2)?2:(r3!=g3)?3:(r4!=g4)?4:
                             (r5!=g5)?5:(r6!=g6)?6:(r7!=g7)?7:(r8!=g8)?8:9;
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

static int count_lg_cr(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (as_if_lgammaf_cr(fabsf(a[i])) < 2.0f); return c;
}

static void check_samples(void) {
    enum { N = 1048576 };
    _Alignas(64) static float buf[N];
    uint32_t rng = 0x16a44a01u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        buf[i] = -8.0f + (16.0f * (float)(rng >> 8) / 16777216.0f);
    }

    sweep_count("k_bench_lg_asif", "count_lg_cr",
                k_bench_lg_asif(buf, N), count_lg_cr(buf, N), N);
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("lgamma-native", jobs, inputs, 10);
    return 0;
}

#endif
