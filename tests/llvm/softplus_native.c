/* Compare 10 predicates compiled with the pass `as-if-softplus` (llvm/Softplus.h) on every
 * binary32 input with the scalar as_if_softplusf_cr and as_if_logsigmoidf_cr. This tests
 * the pass, not the accuracy of the scalar reference. Includes the thresholds 0x3f3180bc
 * (x = 0x39ea41d0) and 0xbf3180bd (x = 0xb9ea41d0) next to double-rounding inputs.
 * A fixed sample checks array counts against system libm expressions.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

extern float softplusf(float) __attribute__((const));
extern float logsigmoidf(float) __attribute__((const));

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_sp_gt_1(float x)       { return softplusf(x) >  1.0f; }
__attribute__((noinline)) int k_sp_eq_0(float x)       { return softplusf(x) == 0.0f; }
__attribute__((noinline)) int k_sp_lt_0(float x)       { return softplusf(x) <  0.0f; }
__attribute__((noinline)) int k_sp_gt_trap(float x)    { return softplusf(x) >  0x1.630178p-1f; } /* 0x3f3180bc */
__attribute__((noinline)) int k_sp_not_le_1(float x)   { return !(softplusf(x) <= 1.0f); }
__attribute__((noinline)) int k_ls_lt_neg1(float x)    { return logsigmoidf(x) <  -1.0f; }
__attribute__((noinline)) int k_ls_eq_0(float x)       { return logsigmoidf(x) == 0.0f; }
__attribute__((noinline)) int k_ls_gt_0(float x)       { return logsigmoidf(x) >  0.0f; }
__attribute__((noinline)) int k_ls_le_trap(float x)    { return logsigmoidf(x) <= -0x1.63017ap-1f; } /* 0xbf3180bd */
__attribute__((noinline)) int k_ls_not_ge_n1(float x)  { return !(logsigmoidf(x) >= -1.0f); }

__attribute__((noinline)) int k_bench_sp_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (softplusf(a[i]) > 1.0f); return c;
}
__attribute__((noinline)) int k_bench_ls_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (logsigmoidf(a[i]) < -1.0f); return c;
}

#else

#include "sweep_domain.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_sp_gt_1(float x);
extern int k_sp_eq_0(float x);
extern int k_sp_lt_0(float x);
extern int k_sp_gt_trap(float x);
extern int k_sp_not_le_1(float x);
extern int k_ls_lt_neg1(float x);
extern int k_ls_eq_0(float x);
extern int k_ls_gt_0(float x);
extern int k_ls_le_trap(float x);
extern int k_ls_not_ge_n1(float x);
extern int k_bench_sp_asif(const float *a, int n);
extern int k_bench_ls_asif(const float *a, int n);

static void *worker(void *arg) {
    SweepJob *j = arg;
    uint64_t next = j->start;
    uint64_t errs = 0;
    const float sp_trap = asif_mc_u2f(0x3f3180bcu);
    const float ls_trap = asif_mc_u2f(0xbf3180bdu);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x  = asif_mc_u2f((uint32_t)u);
        float sp = as_if_softplusf_cr(x);
        float ls = as_if_logsigmoidf_cr(x);
        int r0 = (sp >  1.0f),     g0 = k_sp_gt_1(x);
        int r1 = (sp == 0.0f),     g1 = k_sp_eq_0(x);
        int r2 = (sp <  0.0f),     g2 = k_sp_lt_0(x);
        int r3 = (sp >  sp_trap),  g3 = k_sp_gt_trap(x);
        int r4 = !(sp <= 1.0f),    g4 = k_sp_not_le_1(x);
        int r5 = (ls <  -1.0f),    g5 = k_ls_lt_neg1(x);
        int r6 = (ls == 0.0f),     g6 = k_ls_eq_0(x);
        int r7 = (ls >  0.0f),     g7 = k_ls_gt_0(x);
        int r8 = (ls <= ls_trap),  g8 = k_ls_le_trap(x);
        int r9 = !(ls >= -1.0f),   g9 = k_ls_not_ge_n1(x);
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

static int count_sp_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) {
        float x = a[i];
        float y = (x > 0.0f) ? (x + log1pf(expf(-x))) : log1pf(expf(x));
        c += (y > 1.0f);
    }
    return c;
}
static int count_ls_libm(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) {
        float nx = -a[i];
        float y = -((nx > 0.0f) ? (nx + log1pf(expf(-nx))) : log1pf(expf(nx)));
        c += (y < -1.0f);
    }
    return c;
}

static void check_samples(void) {
    enum { N = 1 << 20 };
    static float ax[N];
    uint32_t rng = 0x51a7c93bu;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) * (1.0f / 16777216.0f);
        ax[i] = -8.0f + 16.0f * u;
    }

    sweep_count("k_bench_sp_asif", "count_sp_libm",
                k_bench_sp_asif(ax, N), count_sp_libm(ax, N), N);
    sweep_count("k_bench_ls_asif", "count_ls_libm",
                k_bench_ls_asif(ax, N), count_ls_libm(ax, N), N);
}

int main(void) {
    check_samples();
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, worker);
    sweep_report("softplus-native", jobs, inputs, 10);
    return 0;
}

#endif
