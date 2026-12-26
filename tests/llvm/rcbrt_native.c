/* Compare 10 predicates compiled with the pass `as-if-rcbrt` (llvm/Rcbrt.h) on every
 * binary32 input with the scalar as_if_rcbrtf_cr and as_if_erfcinvf_cr. This tests the
 * pass, not the accuracy of the scalar reference. Includes the pole of rcbrtf at each
 * zero, and erfcinvf on [0, 2] with NaN outside.
 * A fixed sample checks array counts against local scalar predicates.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

extern float rcbrtf(float) __attribute__((const));
extern float erfcinvf(float) __attribute__((const));

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_rc_lt_1(float x)       { return rcbrtf(x) <  1.0f; }
__attribute__((noinline)) int k_rc_gt_0(float x)       { return rcbrtf(x) >  0.0f; }
__attribute__((noinline)) int k_rc_lt_0(float x)       { return rcbrtf(x) <  0.0f; }
__attribute__((noinline)) int k_rc_le_neg1(float x)    { return rcbrtf(x) <= -1.0f; }
__attribute__((noinline)) int k_rc_not_ge_half(float x){ return !(rcbrtf(x) >= 0.5f); }
__attribute__((noinline)) int k_ec_gt_1(float x)       { return erfcinvf(x) >  1.0f; }
__attribute__((noinline)) int k_ec_lt_neg1(float x)    { return erfcinvf(x) < -1.0f; }
__attribute__((noinline)) int k_ec_eq_0(float x)       { return erfcinvf(x) == 0.0f; }
__attribute__((noinline)) int k_ec_eq_pinf(float x)    { return erfcinvf(x) == __builtin_inff(); }
__attribute__((noinline)) int k_ec_not_le_half(float x){ return !(erfcinvf(x) <= 0.5f); }

__attribute__((noinline)) int k_bench_rc_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (rcbrtf(a[i]) < 1.0f); return c;
}
__attribute__((noinline)) int k_bench_ec_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (erfcinvf(a[i]) > 1.0f); return c;
}

#else

#include "sweep_domain.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_rc_lt_1(float x);
extern int k_rc_gt_0(float x);
extern int k_rc_lt_0(float x);
extern int k_rc_le_neg1(float x);
extern int k_rc_not_ge_half(float x);
extern int k_ec_gt_1(float x);
extern int k_ec_lt_neg1(float x);
extern int k_ec_eq_0(float x);
extern int k_ec_eq_pinf(float x);
extern int k_ec_not_le_half(float x);
extern int k_bench_rc_asif(const float *a, int n);
extern int k_bench_ec_asif(const float *a, int n);

static void *worker(void *arg) {
    SweepJob *j = arg;
    uint64_t next = j->start;
    uint64_t errs = 0;
    const float pinf = __builtin_inff();
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x  = asif_mc_u2f((uint32_t)u);
        float rc = as_if_rcbrtf_cr(x);
        float ec = as_if_erfcinvf_cr(x);
        int r0 = (rc <  1.0f),   g0 = k_rc_lt_1(x);
        int r1 = (rc >  0.0f),   g1 = k_rc_gt_0(x);
        int r2 = (rc <  0.0f),   g2 = k_rc_lt_0(x);
        int r3 = (rc <= -1.0f),  g3 = k_rc_le_neg1(x);
        int r4 = !(rc >= 0.5f),  g4 = k_rc_not_ge_half(x);
        int r5 = (ec >  1.0f),   g5 = k_ec_gt_1(x);
        int r6 = (ec < -1.0f),   g6 = k_ec_lt_neg1(x);
        int r7 = (ec == 0.0f),   g7 = k_ec_eq_0(x);
        int r8 = (ec == pinf),   g8 = k_ec_eq_pinf(x);
        int r9 = !(ec <= 0.5f),  g9 = k_ec_not_le_half(x);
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

static int count_rc_cr(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (as_if_rcbrtf_cr(a[i]) < 1.0f); return c;
}
static int count_ec_cr(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (as_if_erfcinvf_cr(a[i]) > 1.0f); return c;
}

static void check_samples(void) {
    enum { N = 1048576 };
    _Alignas(64) static float buf_r[N];
    _Alignas(64) static float buf_e[N];
    uint32_t rng = 0x4cb40001u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        buf_r[i] = -8.0f + (16.0f * (float)(rng >> 8) / 16777216.0f);
        rng = rng * 1664525u + 1013904223u;
        buf_e[i] = 0.0001f + (1.9998f * (float)(rng >> 8) / 16777216.0f);
    }

    sweep_count("k_bench_rc_asif", "count_rc_cr",
                k_bench_rc_asif(buf_r, N), count_rc_cr(buf_r, N), N);
    sweep_count("k_bench_ec_asif", "count_ec_cr",
                k_bench_ec_asif(buf_e, N), count_ec_cr(buf_e, N), N);
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("rcbrt-native", jobs, inputs, 10);
    return 0;
}

#endif
