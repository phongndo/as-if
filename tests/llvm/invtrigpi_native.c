/* Compare 12 predicates compiled with the pass `as-if-inv-trigpi` (llvm/InvTrigPi.h) on
 * every binary32 input with the scalar as_if_{asin,acos,atan}pif_cr. This tests the pass,
 * not the accuracy of the scalar reference. Includes the threshold 0x3e70d331 next to the
 * double-rounding inputs +-0x3f693531 of atanpif.
 * A fixed sample checks array counts against system libm expressions.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

extern float asinpif(float) __attribute__((const));
extern float acospif(float) __attribute__((const));
extern float atanpif(float) __attribute__((const));

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_asinpi_lt_q(float x)      { return asinpif(x) <  0.25f; }
__attribute__((noinline)) int k_asinpi_eq_half(float x)   { return asinpif(x) == 0.5f; }
__attribute__((noinline)) int k_asinpi_not_le_0(float x)  { return !(asinpif(x) <= 0.0f); }
__attribute__((noinline)) int k_acospi_lt_q(float x)      { return acospif(x) <  0.25f; }
__attribute__((noinline)) int k_acospi_ge_half(float x)   { return acospif(x) >= 0.5f; }
__attribute__((noinline)) int k_acospi_eq_1(float x)      { return acospif(x) == 1.0f; }
__attribute__((noinline)) int k_acospi_not_le_q(float x)  { return !(acospif(x) <= 0.25f); }
__attribute__((noinline)) int k_atanpi_lt_q(float x)      { return atanpif(x) <  0.25f; }
__attribute__((noinline)) int k_atanpi_eq_half(float x)   { return atanpif(x) == 0.5f; }
__attribute__((noinline)) int k_atanpi_gt_half(float x)   { return atanpif(x) >  0.5f; }
__attribute__((noinline)) int k_atanpi_le_trap(float x)   { return atanpif(x) <= 0x1.e1a662p-3f; } /* 0x3e70d331 */
__attribute__((noinline)) int k_atanpi_ne_0(float x)      { return atanpif(x) != 0.0f; }

__attribute__((noinline)) int k_bench_asinpi_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (asinpif(a[i]) < 0.25f); return c;
}
__attribute__((noinline)) int k_bench_acospi_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (acospif(a[i]) < 0.25f); return c;
}
__attribute__((noinline)) int k_bench_atanpi_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (atanpif(a[i]) < 0.25f); return c;
}

#else

#include "sweep_domain.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_asinpi_lt_q(float x);
extern int k_asinpi_eq_half(float x);
extern int k_asinpi_not_le_0(float x);
extern int k_acospi_lt_q(float x);
extern int k_acospi_ge_half(float x);
extern int k_acospi_eq_1(float x);
extern int k_acospi_not_le_q(float x);
extern int k_atanpi_lt_q(float x);
extern int k_atanpi_eq_half(float x);
extern int k_atanpi_gt_half(float x);
extern int k_atanpi_le_trap(float x);
extern int k_atanpi_ne_0(float x);
extern int k_bench_asinpi_asif(const float *a, int n);
extern int k_bench_acospi_asif(const float *a, int n);
extern int k_bench_atanpi_asif(const float *a, int n);

static void *worker(void *arg) {
    SweepJob *j = arg;
    uint64_t next = j->start;
    uint64_t errs = 0;
    const float trap = asif_mc_u2f(0x3e70d331u);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float a = as_if_asinpif_cr(x);
        float c = as_if_acospif_cr(x);
        float t = as_if_atanpif_cr(x);
        int r0  = (a <  0.25f),   g0  = k_asinpi_lt_q(x);
        int r1  = (a == 0.5f),    g1  = k_asinpi_eq_half(x);
        int r2  = !(a <= 0.0f),   g2  = k_asinpi_not_le_0(x);
        int r3  = (c <  0.25f),   g3  = k_acospi_lt_q(x);
        int r4  = (c >= 0.5f),    g4  = k_acospi_ge_half(x);
        int r5  = (c == 1.0f),    g5  = k_acospi_eq_1(x);
        int r6  = !(c <= 0.25f),  g6  = k_acospi_not_le_q(x);
        int r7  = (t <  0.25f),   g7  = k_atanpi_lt_q(x);
        int r8  = (t == 0.5f),    g8  = k_atanpi_eq_half(x);
        int r9  = (t >  0.5f),    g9  = k_atanpi_gt_half(x);
        int r10 = (t <= trap),    g10 = k_atanpi_le_trap(x);
        int r11 = (t != 0.0f),    g11 = k_atanpi_ne_0(x);
        if (r0 != g0 || r1 != g1 || r2 != g2 || r3 != g3 || r4 != g4 || r5 != g5 ||
            r6 != g6 || r7 != g7 || r8 != g8 || r9 != g9 || r10 != g10 || r11 != g11) {
            if (errs == 0) {
                j->first_u = (uint32_t)u;
                j->first_k = (r0!=g0)?0:(r1!=g1)?1:(r2!=g2)?2:(r3!=g3)?3:(r4!=g4)?4:(r5!=g5)?5:
                             (r6!=g6)?6:(r7!=g7)?7:(r8!=g8)?8:(r9!=g9)?9:(r10!=g10)?10:11;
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

static int count_asinpi_libm(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (asinpif(a[i]) < 0.25f); return c;
}
static int count_acospi_libm(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (acospif(a[i]) < 0.25f); return c;
}
static int count_atanpi_libm(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (atanpif(a[i]) < 0.25f); return c;
}

static void check_samples(void) {
    enum { N = 1 << 20 };
    static float au[N];
    static float at[N];
    uint32_t rng = 0x3b8e4c19u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) * (1.0f / 16777216.0f);
        au[i] = -0.99f + 1.98f * u;
        at[i] = -10.0f + 20.0f * u;
    }

    sweep_count("k_bench_asinpi_asif", "count_asinpi_libm",
                k_bench_asinpi_asif(au, N), count_asinpi_libm(au, N), N);
    sweep_count("k_bench_acospi_asif", "count_acospi_libm",
                k_bench_acospi_asif(au, N), count_acospi_libm(au, N), N);
    sweep_count("k_bench_atanpi_asif", "count_atanpi_libm",
                k_bench_atanpi_asif(at, N), count_atanpi_libm(at, N), N);
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("invtrigpi-native", jobs, inputs, 12);
    return 0;
}

#endif
