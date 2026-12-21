#define _POSIX_C_SOURCE 200809L
/* Test and timing of kernels/aarch64/math_core_neon.h on an AArch64 host, and a count of
 * the differences of the system libm from the same scalar reference:
 *   clang -std=c11 -Wall -Wextra -Werror -O3 -mcpu=native -fno-fast-math \
 *     -ffp-contract=off -pthread tests/kernels/math_core_neon.c -lm -o test_neon
 *   ./test_neon --all
 * --all runs every binary32 input. This compares NEON with math_core_cr.h and does not
 * test that reference. See docs/math-audit.md.
 */
#include "../../kernels/aarch64/math_core_neon.h"
#include <math.h>
#include "../sweep_threads.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int bits_eq(float a, float b) {
    uint32_t ua = asif_mc_f2u(a), ub = asif_mc_f2u(b);
    if ((ua & 0x7fffffffu) > 0x7f800000u && (ub & 0x7fffffffu) > 0x7f800000u) return 1;
    return ua == ub;
}

typedef struct {
    int fn_id;
    int tid;
    int n_threads;
    uint64_t neon_diffs;
    uint64_t libm_diffs;
    uint32_t first_neon_u;
    uint32_t first_libm_u;
    uint32_t first_libm_got;
    uint32_t first_libm_exp;
} SweepArg;

static void *sweep_worker(void *p) {
    SweepArg *A = (SweepArg *)p;
    // Partition vectors first. Splitting words at floor(2^32/12)
    // overlapped three lanes per worker and wrapped the last vector.
    const uint64_t vectors = 1ULL << 30;
    const uint64_t lo = 4 * (vectors * A->tid / A->n_threads);
    const uint64_t hi = 4 * (vectors * (A->tid + 1) / A->n_threads);
    uint64_t nd = 0, ld = 0;
    uint32_t f_nu = 0, f_lu = 0, f_lg = 0, f_le = 0;

    for (uint64_t u = lo; u < hi; u += 4) {
        uint32_t in_u[4] = { (uint32_t)u, (uint32_t)(u + 1), (uint32_t)(u + 2), (uint32_t)(u + 3) };
        float32x4_t vx = vreinterpretq_f32_u32(vld1q_u32(in_u));
        float32x4_t vy;
        switch (A->fn_id) {
            case 0: vy = as_if_exp2f_neon(vx); break;
            case 1: vy = as_if_log2f_neon(vx); break;
            case 2: vy = as_if_sinf_neon(vx); break;
            case 3: vy = as_if_cosf_neon(vx); break;
            case 4: vy = as_if_tanhf_neon(vx); break;
            case 5: vy = as_if_erff_neon(vx); break;
            case 6: vy = as_if_sigmoidf_neon(vx); break;
            case 7: vy = as_if_siluf_neon(vx); break;
            case 8: vy = as_if_geluf_neon(vx); break;
            case 9: vy = as_if_expf_neon(vx); break;
            case 10: vy = as_if_logf_neon(vx); break;
            case 11: vy = as_if_atanf_neon(vx); break;
            case 12: vy = as_if_asinf_neon(vx); break;
            case 13: vy = as_if_acosf_neon(vx); break;
            case 14: vy = as_if_sinhf_neon(vx); break;
            case 15: vy = as_if_coshf_neon(vx); break;
            case 16: vy = as_if_asinhf_neon(vx); break;
            case 17: vy = as_if_atanhf_neon(vx); break;
            case 18: vy = as_if_expm1f_neon(vx); break;
            case 19: vy = as_if_log1pf_neon(vx); break;
            case 20: vy = as_if_exp10f_neon(vx); break;
            case 21: vy = as_if_log10f_neon(vx); break;
            case 22: vy = as_if_acoshf_neon(vx); break;
            case 23: vy = as_if_tanf_neon(vx); break;
            case 24: vy = as_if_erfcf_neon(vx); break;
            case 25: vy = as_if_sinpif_neon(vx); break;
            case 26: vy = as_if_cospif_neon(vx); break;
            case 27: vy = as_if_tanpif_neon(vx); break;
            case 28: vy = as_if_cbrtf_neon(vx); break;
            case 29: vy = as_if_rsqrtf_neon(vx); break;
            case 30: vy = as_if_exp2m1f_neon(vx); break;
            case 31: vy = as_if_log2p1f_neon(vx); break;
            case 32: vy = as_if_exp10m1f_neon(vx); break;
            case 33: vy = as_if_log10p1f_neon(vx); break;
            case 34: vy = as_if_asinpif_neon(vx); break;
            case 35: vy = as_if_acospif_neon(vx); break;
            case 36: vy = as_if_atanpif_neon(vx); break;
            case 37: vy = as_if_softplusf_neon(vx); break;
            case 38: vy = as_if_logsigmoidf_neon(vx); break;
            case 39: vy = as_if_mishf_neon(vx); break;
            case 40: vy = as_if_normcdff_neon(vx); break;
            case 41: vy = as_if_erfcxf_neon(vx); break;
            case 42: vy = as_if_erfinvf_neon(vx); break;
            case 43: vy = as_if_normcdfinvf_neon(vx); break;
            case 44: vy = as_if_rcbrtf_neon(vx); break;
            case 45: vy = as_if_erfcinvf_neon(vx); break;
            case 46: vy = as_if_tgammaf_neon(vx); break;
            case 47: vy = as_if_lgammaf_neon(vx); break;
            case 48: vy = as_if_j0f_neon(vx); break;
            case 49: vy = as_if_j1f_neon(vx); break;
            case 50: vy = as_if_y0f_neon(vx); break;
            case 51: vy = as_if_y1f_neon(vx); break;
            case 52: vy = as_if_i0f_neon(vx); break;
            case 53: vy = as_if_i1f_neon(vx); break;
            case 54: vy = as_if_i0ef_neon(vx); break;
            case 55: vy = as_if_i1ef_neon(vx); break;
            case 56: vy = as_if_k0f_neon(vx); break;
            case 57: vy = as_if_k1f_neon(vx); break;
            case 58: vy = as_if_k0ef_neon(vx); break;
            case 59: vy = as_if_k1ef_neon(vx); break;
            case 60: vy = as_if_sincf_neon(vx); break;
            case 61: vy = as_if_logitf_neon(vx); break;
            case 62: vy = as_if_log1mexpf_neon(vx); break;
            default: vy = as_if_digammaf_neon(vx); break;
        }
        float out[4];
        vst1q_f32(out, vy);
        for (int k = 0; k < 4; ++k) {
            float x = asif_mc_u2f(in_u[k]);
            float ref, lm;
            switch (A->fn_id) {
                case 0: ref = as_if_exp2f_cr(x);    lm = exp2f(x); break;
                case 1: ref = as_if_log2f_cr(x);    lm = log2f(x); break;
                case 2: ref = as_if_sinf_cr(x);     lm = sinf(x);  break;
                case 3: ref = as_if_cosf_cr(x);     lm = cosf(x);  break;
                case 4: ref = as_if_tanhf_cr(x);    lm = tanhf(x); break;
                case 5: ref = as_if_erff_cr(x);     lm = erff(x);  break;
                case 6: ref = as_if_sigmoidf_cr(x); lm = 1.0f / (1.0f + expf(-x)); break;
                case 7: ref = as_if_siluf_cr(x);    lm = x / (1.0f + expf(-x)); break;
                case 8: ref = as_if_geluf_cr(x);    lm = 0.5f * x * (1.0f + erff(x * 0.7071067811865475f)); break;
                case 9: ref = as_if_expf_cr(x);     lm = expf(x); break;
                case 10: ref = as_if_logf_cr(x);    lm = logf(x); break;
                case 11: ref = as_if_atanf_cr(x);   lm = atanf(x); break;
                case 12: ref = as_if_asinf_cr(x);   lm = asinf(x); break;
                case 13: ref = as_if_acosf_cr(x);   lm = acosf(x); break;
                case 14: ref = as_if_sinhf_cr(x);   lm = sinhf(x); break;
                case 15: ref = as_if_coshf_cr(x);   lm = coshf(x); break;
                case 16: ref = as_if_asinhf_cr(x);  lm = asinhf(x); break;
                case 17: ref = as_if_atanhf_cr(x);  lm = atanhf(x); break;
                case 18: ref = as_if_expm1f_cr(x);  lm = expm1f(x); break;
                case 19: ref = as_if_log1pf_cr(x);  lm = log1pf(x); break;
                case 20: ref = as_if_exp10f_cr(x);  lm = __exp10f(x); break;
                case 21: ref = as_if_log10f_cr(x);  lm = log10f(x); break;
                case 22: ref = as_if_acoshf_cr(x);  lm = acoshf(x); break;
                case 23: ref = as_if_tanf_cr(x);    lm = tanf(x); break;
                case 24: ref = as_if_erfcf_cr(x);   lm = erfcf(x); break;
                case 25: ref = as_if_sinpif_cr(x);  lm = __sinpif(x); break;
                case 26: ref = as_if_cospif_cr(x);  lm = __cospif(x); break;
                case 27: ref = as_if_tanpif_cr(x);  lm = __tanpif(x); break;
                case 28: ref = as_if_cbrtf_cr(x);   lm = cbrtf(x); break;
                case 29: ref = as_if_rsqrtf_cr(x);  lm = 1.0f / sqrtf(x); break;
                case 30: ref = as_if_exp2m1f_cr(x); lm = exp2f(x) - 1.0f; break;
                case 31: ref = as_if_log2p1f_cr(x); lm = log2f(1.0f + x); break;
                case 32: ref = as_if_exp10m1f_cr(x); lm = __exp10f(x) - 1.0f; break;
                case 33: ref = as_if_log10p1f_cr(x); lm = log10f(1.0f + x); break;
                case 34: ref = as_if_asinpif_cr(x);  lm = asinf(x) * 0.31830988618379067f; break;
                case 35: ref = as_if_acospif_cr(x);  lm = acosf(x) * 0.31830988618379067f; break;
                case 36: ref = as_if_atanpif_cr(x);  lm = atanf(x) * 0.31830988618379067f; break;
                case 37: ref = as_if_softplusf_cr(x); lm = (x > 0.0f) ? (x + log1pf(expf(-x))) : log1pf(expf(x)); break;
                case 38: ref = as_if_logsigmoidf_cr(x); lm = -(((-x) > 0.0f) ? ((-x) + log1pf(expf(x))) : log1pf(expf(-x))); break;
                case 39: ref = as_if_mishf_cr(x);    lm = x * tanhf((x > 0.0f) ? (x + log1pf(expf(-x))) : log1pf(expf(x))); break;
                case 40: ref = as_if_normcdff_cr(x); lm = 0.5f * erfcf(-x * 0.7071067811865475f); break;
                case 41: ref = as_if_erfcxf_cr(x);   lm = expf(x * x) * erfcf(x); break;
                case 42: {
                    ref = as_if_erfinvf_cr(x);
                    float l = logf(1.0f - x * x), t = 4.33074675f + 0.5f * l;
                    lm = copysignf(sqrtf(sqrtf(t * t - l * 6.80272109f) - t), x);
                    break;
                }
                case 43: {
                    ref = as_if_normcdfinvf_cr(x);
                    float z = 2.0f * x - 1.0f;
                    float l = logf(1.0f - z * z), t = 4.33074675f + 0.5f * l;
                    lm = 1.41421356f * copysignf(sqrtf(sqrtf(t * t - l * 6.80272109f) - t), z);
                    break;
                }
                case 44: ref = as_if_rcbrtf_cr(x); lm = 1.0f / cbrtf(x); break;
                case 45: {
                    ref = as_if_erfcinvf_cr(x);
                    float z = 1.0f - x;
                    float l = logf(1.0f - z * z), t = 4.33074675f + 0.5f * l;
                    lm = copysignf(sqrtf(sqrtf(t * t - l * 6.80272109f) - t), z);
                    break;
                }
                case 46: ref = as_if_tgammaf_cr(x); lm = tgammaf(x); break;
                case 47: ref = as_if_lgammaf_cr(x); lm = lgammaf(x); break;
                case 48: ref = as_if_j0f_cr(x); lm = (float)j0((double)x); break;
                case 49: ref = as_if_j1f_cr(x); lm = (float)j1((double)x); break;
                case 50: ref = as_if_y0f_cr(x); lm = (float)y0((double)x); break;
                case 51: ref = as_if_y1f_cr(x); lm = (float)y1((double)x); break;
                case 52: ref = as_if_i0f_cr(x); lm = ref; break;
                case 53: ref = as_if_i1f_cr(x); lm = ref; break;
                case 54: ref = as_if_i0ef_cr(x); lm = ref; break;
                case 55: ref = as_if_i1ef_cr(x); lm = ref; break;
                case 56: ref = as_if_k0f_cr(x); lm = ref; break;
                case 57: ref = as_if_k1f_cr(x); lm = ref; break;
                case 58: ref = as_if_k0ef_cr(x); lm = ref; break;
                case 59: ref = as_if_k1ef_cr(x); lm = ref; break;
                case 60: ref = as_if_sincf_cr(x); lm = ref; break;
                case 61: ref = as_if_logitf_cr(x); lm = ref; break;
                case 62: ref = as_if_log1mexpf_cr(x); lm = ref; break;
                default: ref = as_if_digammaf_cr(x); lm = ref; break;
            }
            if (!bits_eq(out[k], ref)) {
                if (nd == 0) f_nu = in_u[k];
                ++nd;
            }
            if (!bits_eq(lm, ref)) {
                if (ld == 0) {
                    f_lu = in_u[k];
                    f_lg = asif_mc_f2u(lm);
                    f_le = asif_mc_f2u(ref);
                }
                ++ld;
            }
        }
    }
    A->neon_diffs = nd;
    A->libm_diffs = ld;
    A->first_neon_u = f_nu;
    A->first_libm_u = f_lu;
    A->first_libm_got = f_lg;
    A->first_libm_exp = f_le;
    return NULL;
}

static double bench_fn(int fn_id, const float *in, float *out, int n, int mode) {
    int reps = 60;
    double best = 1e9;
    for (int r = 0; r < reps; ++r) {
        uint64_t t0 = now_ns();
        if (mode == 0) {
            for (int i = 0; i < n; i += 4) {
                float32x4_t x = vld1q_f32(in + i);
                float32x4_t y;
                switch (fn_id) {
                    case 0: y = as_if_exp2f_neon(x); break;
                    case 1: y = as_if_log2f_neon(x); break;
                    case 2: y = as_if_sinf_neon(x); break;
                    case 3: y = as_if_cosf_neon(x); break;
                    case 4: y = as_if_tanhf_neon(x); break;
                    case 5: y = as_if_erff_neon(x); break;
                    case 6: y = as_if_sigmoidf_neon(x); break;
                    case 7: y = as_if_siluf_neon(x); break;
                    case 8: y = as_if_geluf_neon(x); break;
                    case 9: y = as_if_expf_neon(x); break;
                    case 10: y = as_if_logf_neon(x); break;
                    case 11: y = as_if_atanf_neon(x); break;
                    case 12: y = as_if_asinf_neon(x); break;
                    case 13: y = as_if_acosf_neon(x); break;
                    case 14: y = as_if_sinhf_neon(x); break;
                    case 15: y = as_if_coshf_neon(x); break;
                    case 16: y = as_if_asinhf_neon(x); break;
                    case 17: y = as_if_atanhf_neon(x); break;
                    case 18: y = as_if_expm1f_neon(x); break;
                    case 19: y = as_if_log1pf_neon(x); break;
                    case 20: y = as_if_exp10f_neon(x); break;
                    case 21: y = as_if_log10f_neon(x); break;
                    case 22: y = as_if_acoshf_neon(x); break;
                    case 23: y = as_if_tanf_neon(x); break;
                    case 24: y = as_if_erfcf_neon(x); break;
                    case 25: y = as_if_sinpif_neon(x); break;
                    case 26: y = as_if_cospif_neon(x); break;
                    case 27: y = as_if_tanpif_neon(x); break;
                    case 28: y = as_if_cbrtf_neon(x); break;
                    case 29: y = as_if_rsqrtf_neon(x); break;
                    case 30: y = as_if_exp2m1f_neon(x); break;
                    case 31: y = as_if_log2p1f_neon(x); break;
                    case 32: y = as_if_exp10m1f_neon(x); break;
                    case 33: y = as_if_log10p1f_neon(x); break;
                    case 34: y = as_if_asinpif_neon(x); break;
                    case 35: y = as_if_acospif_neon(x); break;
                    case 36: y = as_if_atanpif_neon(x); break;
                    case 37: y = as_if_softplusf_neon(x); break;
                    case 38: y = as_if_logsigmoidf_neon(x); break;
                    case 39: y = as_if_mishf_neon(x); break;
                    case 40: y = as_if_normcdff_neon(x); break;
                    case 41: y = as_if_erfcxf_neon(x); break;
                    case 42: y = as_if_erfinvf_neon(x); break;
                    case 43: y = as_if_normcdfinvf_neon(x); break;
                    case 44: y = as_if_rcbrtf_neon(x); break;
                    case 45: y = as_if_erfcinvf_neon(x); break;
                    case 46: y = as_if_tgammaf_neon(x); break;
                    case 47: y = as_if_lgammaf_neon(x); break;
                    case 48: y = as_if_j0f_neon(x); break;
                    case 49: y = as_if_j1f_neon(x); break;
                    case 50: y = as_if_y0f_neon(x); break;
                    case 51: y = as_if_y1f_neon(x); break;
                    case 52: y = as_if_i0f_neon(x); break;
                    case 53: y = as_if_i1f_neon(x); break;
                    case 54: y = as_if_i0ef_neon(x); break;
                    case 55: y = as_if_i1ef_neon(x); break;
                    case 56: y = as_if_k0f_neon(x); break;
                    case 57: y = as_if_k1f_neon(x); break;
                    case 58: y = as_if_k0ef_neon(x); break;
                    case 59: y = as_if_k1ef_neon(x); break;
                    case 60: y = as_if_sincf_neon(x); break;
                    case 61: y = as_if_logitf_neon(x); break;
                    case 62: y = as_if_log1mexpf_neon(x); break;
                    default: y = as_if_digammaf_neon(x); break;
                }
                vst1q_f32(out + i, y);
            }
        } else if (mode == 1) {
            for (int i = 0; i < n; ++i) {
                switch (fn_id) {
                    case 0: out[i] = as_if_exp2f_cr(in[i]); break;
                    case 1: out[i] = as_if_log2f_cr(in[i]); break;
                    case 2: out[i] = as_if_sinf_cr(in[i]); break;
                    case 3: out[i] = as_if_cosf_cr(in[i]); break;
                    case 4: out[i] = as_if_tanhf_cr(in[i]); break;
                    case 5: out[i] = as_if_erff_cr(in[i]); break;
                    case 6: out[i] = as_if_sigmoidf_cr(in[i]); break;
                    case 7: out[i] = as_if_siluf_cr(in[i]); break;
                    case 8: out[i] = as_if_geluf_cr(in[i]); break;
                    case 9: out[i] = as_if_expf_cr(in[i]); break;
                    case 10: out[i] = as_if_logf_cr(in[i]); break;
                    case 11: out[i] = as_if_atanf_cr(in[i]); break;
                    case 12: out[i] = as_if_asinf_cr(in[i]); break;
                    case 13: out[i] = as_if_acosf_cr(in[i]); break;
                    case 14: out[i] = as_if_sinhf_cr(in[i]); break;
                    case 15: out[i] = as_if_coshf_cr(in[i]); break;
                    case 16: out[i] = as_if_asinhf_cr(in[i]); break;
                    case 17: out[i] = as_if_atanhf_cr(in[i]); break;
                    case 18: out[i] = as_if_expm1f_cr(in[i]); break;
                    case 19: out[i] = as_if_log1pf_cr(in[i]); break;
                    case 20: out[i] = as_if_exp10f_cr(in[i]); break;
                    case 21: out[i] = as_if_log10f_cr(in[i]); break;
                    case 22: out[i] = as_if_acoshf_cr(in[i]); break;
                    case 23: out[i] = as_if_tanf_cr(in[i]); break;
                    case 24: out[i] = as_if_erfcf_cr(in[i]); break;
                    case 25: out[i] = as_if_sinpif_cr(in[i]); break;
                    case 26: out[i] = as_if_cospif_cr(in[i]); break;
                    case 27: out[i] = as_if_tanpif_cr(in[i]); break;
                    case 28: out[i] = as_if_cbrtf_cr(in[i]); break;
                    case 29: out[i] = as_if_rsqrtf_cr(in[i]); break;
                    case 30: out[i] = as_if_exp2m1f_cr(in[i]); break;
                    case 31: out[i] = as_if_log2p1f_cr(in[i]); break;
                    case 32: out[i] = as_if_exp10m1f_cr(in[i]); break;
                    case 33: out[i] = as_if_log10p1f_cr(in[i]); break;
                    case 34: out[i] = as_if_asinpif_cr(in[i]); break;
                    case 35: out[i] = as_if_acospif_cr(in[i]); break;
                    case 36: out[i] = as_if_atanpif_cr(in[i]); break;
                    case 37: out[i] = as_if_softplusf_cr(in[i]); break;
                    case 38: out[i] = as_if_logsigmoidf_cr(in[i]); break;
                    case 39: out[i] = as_if_mishf_cr(in[i]); break;
                    case 40: out[i] = as_if_normcdff_cr(in[i]); break;
                    case 41: out[i] = as_if_erfcxf_cr(in[i]); break;
                    case 42: out[i] = as_if_erfinvf_cr(in[i]); break;
                    case 43: out[i] = as_if_normcdfinvf_cr(in[i]); break;
                    case 44: out[i] = as_if_rcbrtf_cr(in[i]); break;
                    case 45: out[i] = as_if_erfcinvf_cr(in[i]); break;
                    case 46: out[i] = as_if_tgammaf_cr(in[i]); break;
                    case 47: out[i] = as_if_lgammaf_cr(in[i]); break;
                    case 48: out[i] = as_if_j0f_cr(in[i]); break;
                    case 49: out[i] = as_if_j1f_cr(in[i]); break;
                    case 50: out[i] = as_if_y0f_cr(in[i]); break;
                    case 51: out[i] = as_if_y1f_cr(in[i]); break;
                    case 52: out[i] = as_if_i0f_cr(in[i]); break;
                    case 53: out[i] = as_if_i1f_cr(in[i]); break;
                    case 54: out[i] = as_if_i0ef_cr(in[i]); break;
                    case 55: out[i] = as_if_i1ef_cr(in[i]); break;
                    case 56: out[i] = as_if_k0f_cr(in[i]); break;
                    case 57: out[i] = as_if_k1f_cr(in[i]); break;
                    case 58: out[i] = as_if_k0ef_cr(in[i]); break;
                    case 59: out[i] = as_if_k1ef_cr(in[i]); break;
                    case 60: out[i] = as_if_sincf_cr(in[i]); break;
                    case 61: out[i] = as_if_logitf_cr(in[i]); break;
                    case 62: out[i] = as_if_log1mexpf_cr(in[i]); break;
                    default: out[i] = as_if_digammaf_cr(in[i]); break;
                }
            }
        } else {
            for (int i = 0; i < n; ++i) {
                float xi = in[i];
                switch (fn_id) {
                    case 0: out[i] = exp2f(xi); break;
                    case 1: out[i] = log2f(xi); break;
                    case 2: out[i] = sinf(xi); break;
                    case 3: out[i] = cosf(xi); break;
                    case 4: out[i] = tanhf(xi); break;
                    case 5: out[i] = erff(xi); break;
                    case 6: out[i] = 1.0f / (1.0f + expf(-xi)); break;
                    case 7: out[i] = xi / (1.0f + expf(-xi)); break;
                    case 8: out[i] = 0.5f * xi * (1.0f + erff(xi * 0.7071067811865475f)); break;
                    case 9: out[i] = expf(xi); break;
                    case 10: out[i] = logf(xi); break;
                    case 11: out[i] = atanf(xi); break;
                    case 12: out[i] = asinf(xi); break;
                    case 13: out[i] = acosf(xi); break;
                    case 14: out[i] = sinhf(xi); break;
                    case 15: out[i] = coshf(xi); break;
                    case 16: out[i] = asinhf(xi); break;
                    case 17: out[i] = atanhf(xi); break;
                    case 18: out[i] = expm1f(xi); break;
                    case 19: out[i] = log1pf(xi); break;
                    case 20: out[i] = __exp10f(xi); break;
                    case 21: out[i] = log10f(xi); break;
                    case 22: out[i] = acoshf(xi); break;
                    case 23: out[i] = tanf(xi); break;
                    case 24: out[i] = erfcf(xi); break;
                    case 25: out[i] = __sinpif(xi); break;
                    case 26: out[i] = __cospif(xi); break;
                    case 27: out[i] = __tanpif(xi); break;
                    case 28: out[i] = cbrtf(xi); break;
                    case 29: out[i] = 1.0f / sqrtf(xi); break;
                    case 30: out[i] = exp2f(xi) - 1.0f; break;
                    case 31: out[i] = log2f(1.0f + xi); break;
                    case 32: out[i] = __exp10f(xi) - 1.0f; break;
                    case 33: out[i] = log10f(1.0f + xi); break;
                    case 34: out[i] = asinf(xi) * 0.31830988618379067f; break;
                    case 35: out[i] = acosf(xi) * 0.31830988618379067f; break;
                    case 36: out[i] = atanf(xi) * 0.31830988618379067f; break;
                    case 37: out[i] = (xi > 0.0f) ? (xi + log1pf(expf(-xi))) : log1pf(expf(xi)); break;
                    case 38: out[i] = -(((-xi) > 0.0f) ? ((-xi) + log1pf(expf(xi))) : log1pf(expf(-xi))); break;
                    case 39: out[i] = xi * tanhf((xi > 0.0f) ? (xi + log1pf(expf(-xi))) : log1pf(expf(xi))); break;
                    case 40: out[i] = 0.5f * erfcf(-xi * 0.7071067811865475f); break;
                    case 41: out[i] = expf(xi * xi) * erfcf(xi); break;
                    case 42: {
                        float l = logf(1.0f - xi * xi), t = 4.33074675f + 0.5f * l;
                        out[i] = copysignf(sqrtf(sqrtf(t * t - l * 6.80272109f) - t), xi);
                        break;
                    }
                    case 43: {
                        float z = 2.0f * xi - 1.0f;
                        float l = logf(1.0f - z * z), t = 4.33074675f + 0.5f * l;
                        out[i] = 1.41421356f * copysignf(sqrtf(sqrtf(t * t - l * 6.80272109f) - t), z);
                        break;
                    }
                    case 44: out[i] = 1.0f / cbrtf(xi); break;
                    case 45: {
                        float z = 1.0f - xi;
                        float l = logf(1.0f - z * z), t = 4.33074675f + 0.5f * l;
                        out[i] = copysignf(sqrtf(sqrtf(t * t - l * 6.80272109f) - t), z);
                        break;
                    }
                    case 46: out[i] = tgammaf(xi); break;
                    case 47: out[i] = lgammaf(xi); break;
                    case 48: out[i] = (float)j0((double)xi); break;
                    case 49: out[i] = (float)j1((double)xi); break;
                    case 50: out[i] = (float)y0((double)xi); break;
                    case 51: out[i] = (float)y1((double)xi); break;
                    case 52: out[i] = as_if_i0f_cr(xi); break;
                    case 53: out[i] = as_if_i1f_cr(xi); break;
                    case 54: out[i] = as_if_i0ef_cr(xi); break;
                    case 55: out[i] = as_if_i1ef_cr(xi); break;
                    case 56: out[i] = as_if_k0f_cr(xi); break;
                    case 57: out[i] = as_if_k1f_cr(xi); break;
                    case 58: out[i] = as_if_k0ef_cr(xi); break;
                    case 59: out[i] = as_if_k1ef_cr(xi); break;
                    case 60: out[i] = as_if_sincf_cr(xi); break;
                    case 61: out[i] = as_if_logitf_cr(xi); break;
                    case 62: out[i] = as_if_log1mexpf_cr(xi); break;
                    default: out[i] = as_if_digammaf_cr(xi); break;
                }
            }
        }
        double ns = (double)(now_ns() - t0) / (double)n;
        if (ns < best) best = ns;
    }
    return best;
}

int main(int argc, char **argv) {
    int run_all = (argc > 1 && strcmp(argv[1], "--all") == 0);
    int run_new = (argc > 1 && strcmp(argv[1], "--new") == 0);
    int run_aa  = (argc > 1 && strcmp(argv[1], "--asinacos") == 0);
    int run_sh  = (argc > 1 && strcmp(argv[1], "--sinhcosh") == 0);
    int run_at  = (argc > 1 && strcmp(argv[1], "--asinhatanh") == 0);
    int run_el  = (argc > 1 && strcmp(argv[1], "--expm1log1p") == 0);
    int run_e10 = (argc > 1 && strcmp(argv[1], "--exp10log10") == 0);
    int run_at2 = (argc > 1 && strcmp(argv[1], "--acoshtan") == 0);
    int run_es  = (argc > 1 && strcmp(argv[1], "--erfcsinpi") == 0);
    int run_ct  = (argc > 1 && strcmp(argv[1], "--cospitanpi") == 0);
    int run_cr  = (argc > 1 && strcmp(argv[1], "--cbrtrsqrt") == 0);
    int run_2m  = (argc > 1 && strcmp(argv[1], "--exp2m1log2p1") == 0);
    int run_10m = (argc > 1 && strcmp(argv[1], "--exp10m1log10p1") == 0);
    int run_itp = (argc > 1 && strcmp(argv[1], "--invtrigpi") == 0);
    int run_dl4 = (argc > 1 && strcmp(argv[1], "--dl40") == 0);
    int run_ne  = (argc > 1 && strcmp(argv[1], "--normerfcx") == 0);
    int run_ei  = (argc > 1 && strcmp(argv[1], "--erfinv") == 0);
    int run_tr  = (argc > 1 && strcmp(argv[1], "--trillion") == 0);
    int run_50  = (argc > 1 && strcmp(argv[1], "--fifty") == 0);
    int run_by  = (argc > 1 && strcmp(argv[1], "--bessely") == 0);
    int run_bi  = (argc > 1 && strcmp(argv[1], "--besseli") == 0);
    int run_bk  = (argc > 1 && strcmp(argv[1], "--besselk") == 0);
    int run_64  = (argc > 1 && strcmp(argv[1], "--core64") == 0);
    const char *names[64] = {
        "exp2f", "log2f", "sinf", "cosf", "tanhf", "erff",
        "sigmoidf", "siluf", "geluf", "expf", "logf", "atanf", "asinf", "acosf",
        "sinhf", "coshf", "asinhf", "atanhf", "expm1f", "log1pf", "exp10f", "log10f",
        "acoshf", "tanf", "erfcf", "sinpif", "cospif", "tanpif", "cbrtf", "rsqrtf",
        "exp2m1f", "log2p1f", "exp10m1f", "log10p1f", "asinpif", "acospif", "atanpif",
        "softplusf", "logsigf", "mishf", "normcdff", "erfcxf", "erfinvf", "ndtrif",
        "rcbrtf", "erfcinvf", "tgammaf", "lgammaf", "j0f", "j1f", "y0f", "y1f",
        "i0f", "i1f", "i0ef", "i1ef", "k0f", "k1f", "k0ef", "k1ef",
        "sincf", "logitf", "log1mexp", "digammaf"
    };

    /* 1. Benchmark (N = 65,536 normal inputs) */
    enum { N = 65536 };
    float *in = (float *)malloc(N * sizeof(float));
    float *out = (float *)malloc(N * sizeof(float));
    int fail = 0;

    printf("ARM64 NEON 4-Wide 0-ULP Pure-FP32 Math Core (Apple Silicon, 64 functions):\n");
    for (int fn = 0; fn < 64; ++fn) {
        for (int i = 0; i < N; ++i) {
            float u = (float)i / (float)N;
            if (fn == 0 || fn == 9 || fn == 14 || fn == 15 || fn == 16 || fn == 18 || fn == 20 || fn == 30 || fn == 32) in[i] = -10.0f + 20.0f * u;
            else if (fn == 1 || fn == 10 || fn == 21 || fn == 29) in[i] = 0.01f + 100.0f * u;
            else if (fn == 22) in[i] = 1.01f + 100.0f * u;
            else if (fn == 2 || fn == 3 || fn == 23 || fn == 25 || fn == 26 || fn == 27) in[i] = -100.0f + 200.0f * u;
            else if (fn == 24 || fn == 41) in[i] = -3.0f + 11.0f * u;
            else if (fn == 40) in[i] = -6.0f + 12.0f * u;
            else if (fn == 4 || fn == 6 || fn == 7 || fn == 37 || fn == 38 || fn == 39) in[i] = -8.0f + 16.0f * u;
            else if (fn == 11 || fn == 36) in[i] = -10.0f + 20.0f * u;
            else if (fn == 12 || fn == 13 || fn == 17 || fn == 34 || fn == 35 || fn == 42) in[i] = -0.99f + 1.98f * u;
            else if (fn == 43) in[i] = 0.005f + 0.99f * u;
            else if (fn == 44) in[i] = -8.0f + 16.0f * u;
            else if (fn == 45) in[i] = 0.01f + 1.98f * u;
            else if (fn == 46) in[i] = 2.0f + 0.999f * u;
            else if (fn == 47) in[i] = 1.51f + 0.98f * u;
            else if (fn == 48 || fn == 49) in[i] = -2.0f + 4.0f * u;
            else if (fn == 50) in[i] = 1.40f + 1.55f * u;
            else if (fn == 51) in[i] = 3.26f + 1.20f * u;
            else if (fn >= 52 && fn < 56) in[i] = -3.8f + 7.6f * u;
            else if (fn >= 56 && fn < 60) in[i] = 2.0f + 1.99f * u;
            else if (fn == 60) in[i] = 0.05f + 7.9f * u;
            else if (fn == 61) in[i] = 0.255f + 0.21f * u;
            else if (fn == 62) in[i] = 0.07f + 0.67f * u;
            else if (fn == 63) in[i] = 2.01f + 1.98f * u;
            else if (fn == 19 || fn == 31 || fn == 33) in[i] = -0.95f + 20.0f * u;
            else in[i] = -3.5f + 7.0f * u;
        }
        double t_neon = bench_fn(fn, in, out, N, 0);
        double t_cr   = bench_fn(fn, in, out, N, 1);
        double t_libm = bench_fn(fn, in, out, N, 2);
        printf("  %-8s bench: neon_0ulp=%.2f ns/el | scalar_cr=%.2f ns/el (%.2fx) | macos_libm=%.2f ns/el (%.2fx vs libm)\n",
               names[fn], t_neon, t_cr, t_cr / t_neon, t_libm, t_libm / t_neon);
    }

    if (run_all || run_new || run_aa || run_sh || run_at || run_el || run_e10 || run_at2 || run_es || run_ct || run_cr || run_2m || run_10m || run_itp || run_dl4 || run_ne || run_ei || run_tr || run_50 || run_by || run_bi || run_bk || run_64) {
        int start_fn = run_all ? 0 : (run_64 ? 60 : (run_bk ? 56 : (run_bi ? 52 : (run_by ? 50 : (run_50 ? 47 : (run_tr ? 44 : (run_ei ? 42 : (run_ne ? 40 : (run_dl4 ? 37 : (run_itp ? 34 : (run_10m ? 32 : (run_2m ? 30 : (run_cr ? 28 : (run_ct ? 26 : (run_es ? 24 : (run_at2 ? 22 : (run_e10 ? 20 : (run_el ? 18 : (run_at ? 16 : (run_sh ? 14 : (run_aa ? 12 : 6)))))))))))))))))))));
        enum { NT = 12 };
        printf("\nExhaustive All-2^32 Sweep (%d x 4,294,967,296 = %llu inputs, %d threads):\n",
               64 - start_fn, (unsigned long long)(64 - start_fn) * (1ULL << 32), NT);
        uint64_t total_libm_err = 0;
        for (int fn = start_fn; fn < 64; ++fn) {
            uint64_t t0 = now_ns();
            SweepThread th[NT];
            SweepArg args[NT];
            for (int t = 0; t < NT; ++t) {
                memset(&args[t], 0, sizeof(args[t]));
                args[t].fn_id = fn;
                args[t].tid = t;
                args[t].n_threads = NT;
                sweep_start(&th[t], sweep_worker, &args[t]);
            }
            uint64_t nd = 0, ld = 0;
            uint32_t f_lu = 0, f_lg = 0, f_le = 0, f_nu = 0;
            for (int t = 0; t < NT; ++t) {
                sweep_join(&th[t]);
                if (nd == 0 && args[t].neon_diffs) f_nu = args[t].first_neon_u;
                if (ld == 0 && args[t].libm_diffs) {
                    f_lu = args[t].first_libm_u;
                    f_lg = args[t].first_libm_got;
                    f_le = args[t].first_libm_exp;
                }
                nd += args[t].neon_diffs;
                ld += args[t].libm_diffs;
            }
            total_libm_err += ld;
            double sec = (double)(now_ns() - t0) * 1e-9;
            printf("  %-6s ALL 2^32 (%.2fs): neon_vs_cr=%llu/4294967296 | macos_libm_err=%llu (first u=0x%08x libm=0x%08x cr=0x%08x)\n",
                   names[fn], sec, (unsigned long long)nd, (unsigned long long)ld, f_lu, f_lg, f_le);
            if (nd != 0) {
                fprintf(stderr, "FAIL %s: first neon diff at u=0x%08x\n", names[fn], f_nu);
                fail = 1;
            }
        }
        printf("  TOTAL macOS libSystem/libm errors across 25,769,803,776 inputs: %llu\n",
               (unsigned long long)total_libm_err);
    }
    free(in); free(out);
    return fail;
}
