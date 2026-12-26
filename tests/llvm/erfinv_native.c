/* Compare 10 predicates compiled with the pass `as-if-erfinv` (llvm/ErfInv.h) on every
 * binary32 input with the scalar as_if_erfinvf_cr and as_if_normcdfinvf_cr. This tests the
 * pass, not the accuracy of the scalar reference. Covers erfinvf on [-1, 1] and
 * normcdfinvf / ndtrif on [0, 1] with their poles.
 * A fixed sample checks array counts against local scalar predicates.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

extern float erfinvf(float) __attribute__((const));
extern float normcdfinvf(float) __attribute__((const));

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_ei_gt_1(float x)       { return erfinvf(x) >  1.0f; }
__attribute__((noinline)) int k_ei_lt_neg1(float x)    { return erfinvf(x) < -1.0f; }
__attribute__((noinline)) int k_ei_eq_0(float x)       { return erfinvf(x) == 0.0f; }
__attribute__((noinline)) int k_ei_eq_pinf(float x)    { return erfinvf(x) == __builtin_inff(); }
__attribute__((noinline)) int k_ei_not_le_half(float x){ return !(erfinvf(x) <= 0.5f); }
__attribute__((noinline)) int k_ni_lt_neg2(float p)    { return normcdfinvf(p) < -2.0f; }
__attribute__((noinline)) int k_ni_gt_196(float p)     { return normcdfinvf(p) >  1.96f; }
__attribute__((noinline)) int k_ni_eq_0(float p)       { return normcdfinvf(p) == 0.0f; }
__attribute__((noinline)) int k_ni_eq_ninf(float p)    { return normcdfinvf(p) == -__builtin_inff(); }
__attribute__((noinline)) int k_ni_not_ge_1(float p)   { return !(normcdfinvf(p) >= 1.0f); }

__attribute__((noinline)) int k_bench_ei_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (erfinvf(a[i]) > 1.0f); return c;
}
__attribute__((noinline)) int k_bench_ni_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (normcdfinvf(a[i]) > 1.96f); return c;
}

#else

#include "sweep_domain.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_ei_gt_1(float x);
extern int k_ei_lt_neg1(float x);
extern int k_ei_eq_0(float x);
extern int k_ei_eq_pinf(float x);
extern int k_ei_not_le_half(float x);
extern int k_ni_lt_neg2(float p);
extern int k_ni_gt_196(float p);
extern int k_ni_eq_0(float p);
extern int k_ni_eq_ninf(float p);
extern int k_ni_not_ge_1(float p);
extern int k_bench_ei_asif(const float *a, int n);
extern int k_bench_ni_asif(const float *a, int n);

static void *worker(void *arg) {
    SweepJob *j = arg;
    uint64_t next = j->start;
    uint64_t errs = 0;
    const float pinf = __builtin_inff();
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x  = asif_mc_u2f((uint32_t)u);
        float ei = as_if_erfinvf_cr(x);
        float ni = as_if_normcdfinvf_cr(x);
        int r0 = (ei >  1.0f),   g0 = k_ei_gt_1(x);
        int r1 = (ei < -1.0f),   g1 = k_ei_lt_neg1(x);
        int r2 = (ei == 0.0f),   g2 = k_ei_eq_0(x);
        int r3 = (ei == pinf),   g3 = k_ei_eq_pinf(x);
        int r4 = !(ei <= 0.5f),  g4 = k_ei_not_le_half(x);
        int r5 = (ni < -2.0f),   g5 = k_ni_lt_neg2(x);
        int r6 = (ni >  1.96f),  g6 = k_ni_gt_196(x);
        int r7 = (ni == 0.0f),   g7 = k_ni_eq_0(x);
        int r8 = (ni == -pinf),  g8 = k_ni_eq_ninf(x);
        int r9 = !(ni >= 1.0f),  g9 = k_ni_not_ge_1(x);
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

static int count_ei_cr(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (as_if_erfinvf_cr(a[i]) > 1.0f); return c;
}
static int count_ni_cr(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (as_if_normcdfinvf_cr(a[i]) > 1.96f); return c;
}

static void check_samples(void) {
    enum { N = 1048576 };
    _Alignas(64) static float buf_e[N];
    _Alignas(64) static float buf_n[N];
    uint32_t rng = 0xe4f10001u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        buf_e[i] = -0.9999f + (1.9998f * (float)(rng >> 8) / 16777216.0f);
        rng = rng * 1664525u + 1013904223u;
        buf_n[i] = 0.0001f + (0.9998f * (float)(rng >> 8) / 16777216.0f);
    }

    sweep_count("k_bench_ei_asif", "count_ei_cr",
                k_bench_ei_asif(buf_e, N), count_ei_cr(buf_e, N), N);
    sweep_count("k_bench_ni_asif", "count_ni_cr",
                k_bench_ni_asif(buf_n, N), count_ni_cr(buf_n, N), N);
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("erfinv-native", jobs, inputs, 10);
    return 0;
}

#endif
