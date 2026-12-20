/* Bit-exact 32-lane canonical two-pass LayerNorm & GroupNorm
 * (AsIf/Optimizations/LayerNorm.lean, AsIf/X86/LayerNorm.lean).
 *
 * Canonical specification (bit-identical across Zen 5 AVX-512, Apple M5 Pro
 * ARM64 NEON, and portable strict-IEEE scalar C):
 *   1. Pass 1 (Mean): 32 parallel IEEE-754 accumulators:
 *        acc[k] = acc[k] + x[32*t + k]  (ELF-proved on x86-64: as_if_layernorm_sum32_loop)
 *      Fixed 5-stage binary tree reduce -> mu = sum * (1.0f / (float)d).
 *   2. Pass 2 (Centered Variance, avoiding E[x^2] - E[x]^2 cancellation):
 *        var[k] = fmaf(x[32*t + k] - mu, x[32*t + k] - mu, var[k])
 *        (ELF-proved on x86-64: as_if_layernorm_var32_loop)
 *      Fixed 5-stage binary tree reduce ->
 *      inv_std = as_if_rsqrtf_cr_scalar(fmaf(vsum, inv_d, eps))  (0-ULP, zero-FP64!).
 *   3. Pass 3 (Affine Normalize, strictly no contraction outside explicit fmaf):
 *        y[i] = fmaf(((x[i] - mu) * inv_std), gamma[i], beta[i])
 *        (or for GroupNorm: per-channel gamma[c], beta[c]).
 */
#ifndef AS_IF_LLM_LAYERNORM_H
#define AS_IF_LLM_LAYERNORM_H

#include "rsqrt_cr.h"
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(__x86_64__) && defined(__AVX512F__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif

#pragma STDC FP_CONTRACT OFF

#ifdef __x86_64__
extern void as_if_layernorm_sum32_loop(float *acc32, const float *x, size_t n_blocks);
extern void as_if_layernorm_var32_loop(float *acc32, const float *x, size_t n_blocks, float mu);
#endif

static inline float as_if_ln_tree_reduce32(const float acc[32]) {
    float s16[16], s8[8], s4[4], s2[2];
    for (int i = 0; i < 16; i++) s16[i] = acc[i] + acc[i + 16];
    for (int i = 0; i < 8;  i++) s8[i]  = s16[i] + s16[i + 8];
    for (int i = 0; i < 4;  i++) s4[i]  = s8[i]  + s8[i + 4];
    for (int i = 0; i < 2;  i++) s2[i]  = s4[i]  + s4[i + 2];
    return s2[0] + s2[1];
}

/* Portable strict-IEEE scalar reference matching AsIf.LayerNorm.layerNorm32Row bit-for-bit. */
static inline void as_if_layernorm32_scalar_row(float *restrict out,
                                                const float *restrict x,
                                                const float *restrict gamma,
                                                const float *restrict beta,
                                                size_t d, float eps) {
    float acc[32];
    size_t n_blocks = d / 32;
    memset(acc, 0, sizeof(acc));
    for (size_t b = 0; b < n_blocks; b++) {
        const float *xb = x + 32 * b;
        for (int k = 0; k < 32; k++) acc[k] = acc[k] + xb[k];
    }
    float inv_d = 1.0f / (float)d;
    float mu = as_if_ln_tree_reduce32(acc) * inv_d;

    memset(acc, 0, sizeof(acc));
    for (size_t b = 0; b < n_blocks; b++) {
        const float *xb = x + 32 * b;
        for (int k = 0; k < 32; k++) {
            float diff = xb[k] - mu;
            acc[k] = fmaf(diff, diff, acc[k]);
        }
    }
    float var_sum = as_if_ln_tree_reduce32(acc);
    float inv_std = as_if_rsqrtf_cr_scalar(fmaf(var_sum, inv_d, eps));
    for (size_t i = 0; i < n_blocks * 32; i++) {
        float norm = (x[i] - mu) * inv_std;
        out[i] = fmaf(norm, gamma[i], beta[i]);
    }
}

/* Hardware-accelerated canonical 32-lane LayerNorm (AVX-512 ELF-proved Pass 1 & Pass 2
 * on x86-64, 8x NEON on Apple Silicon ARM64, scalar fallback elsewhere). */
static inline void as_if_layernorm32_row(float *restrict out,
                                         const float *restrict x,
                                         const float *restrict gamma,
                                         const float *restrict beta,
                                         size_t d, float eps) {
    size_t n_blocks = d / 32;
    float inv_d = 1.0f / (float)d;
#if defined(__x86_64__)
    float acc[32] __attribute__((aligned(64)));
    memset(acc, 0, sizeof(acc));
    as_if_layernorm_sum32_loop(acc, x, n_blocks);
    float mu = as_if_ln_tree_reduce32(acc) * inv_d;

    memset(acc, 0, sizeof(acc));
    as_if_layernorm_var32_loop(acc, x, n_blocks, mu);
    float var_sum = as_if_ln_tree_reduce32(acc);
    float inv_std = as_if_rsqrtf_cr_scalar(fmaf(var_sum, inv_d, eps));

#if defined(__AVX512F__)
    __m512 vmu = _mm512_set1_ps(mu);
    __m512 vinv = _mm512_set1_ps(inv_std);
    for (size_t b = 0; b < n_blocks; b++) {
        const float *xb = x + 32 * b;
        const float *gb = gamma + 32 * b;
        const float *bb = beta + 32 * b;
        float *ob = out + 32 * b;
        __m512 x0 = _mm512_loadu_ps(xb);
        __m512 x1 = _mm512_loadu_ps(xb + 16);
        __m512 n0 = _mm512_mul_ps(_mm512_sub_ps(x0, vmu), vinv);
        __m512 n1 = _mm512_mul_ps(_mm512_sub_ps(x1, vmu), vinv);
        __m512 y0 = _mm512_fmadd_ps(n0, _mm512_loadu_ps(gb), _mm512_loadu_ps(bb));
        __m512 y1 = _mm512_fmadd_ps(n1, _mm512_loadu_ps(gb + 16), _mm512_loadu_ps(bb + 16));
        _mm512_storeu_ps(ob, y0);
        _mm512_storeu_ps(ob + 16, y1);
    }
#else
    for (size_t i = 0; i < n_blocks * 32; i++) {
        float norm = (x[i] - mu) * inv_std;
        out[i] = fmaf(norm, gamma[i], beta[i]);
    }
#endif
#elif defined(__aarch64__)
    float32x4_t a0 = vdupq_n_f32(0.0f), a1 = vdupq_n_f32(0.0f);
    float32x4_t a2 = vdupq_n_f32(0.0f), a3 = vdupq_n_f32(0.0f);
    float32x4_t a4 = vdupq_n_f32(0.0f), a5 = vdupq_n_f32(0.0f);
    float32x4_t a6 = vdupq_n_f32(0.0f), a7 = vdupq_n_f32(0.0f);
    for (size_t b = 0; b < n_blocks; b++) {
        const float *xb = x + 32 * b;
        a0 = vaddq_f32(a0, vld1q_f32(xb + 0));  a1 = vaddq_f32(a1, vld1q_f32(xb + 4));
        a2 = vaddq_f32(a2, vld1q_f32(xb + 8));  a3 = vaddq_f32(a3, vld1q_f32(xb + 12));
        a4 = vaddq_f32(a4, vld1q_f32(xb + 16)); a5 = vaddq_f32(a5, vld1q_f32(xb + 20));
        a6 = vaddq_f32(a6, vld1q_f32(xb + 24)); a7 = vaddq_f32(a7, vld1q_f32(xb + 28));
    }
    float32x4_t s16_0 = vaddq_f32(a0, a4), s16_1 = vaddq_f32(a1, a5);
    float32x4_t s16_2 = vaddq_f32(a2, a6), s16_3 = vaddq_f32(a3, a7);
    float32x4_t s4 = vaddq_f32(vaddq_f32(s16_0, s16_2), vaddq_f32(s16_1, s16_3));
    float s4_arr[4];
    vst1q_f32(s4_arr, s4);
    float mu = ((s4_arr[0] + s4_arr[2]) + (s4_arr[1] + s4_arr[3])) * inv_d;

    float32x4_t vmu = vdupq_n_f32(mu);
    a0 = a1 = a2 = a3 = a4 = a5 = a6 = a7 = vdupq_n_f32(0.0f);
    for (size_t b = 0; b < n_blocks; b++) {
        const float *xb = x + 32 * b;
        float32x4_t d0 = vsubq_f32(vld1q_f32(xb + 0), vmu);
        float32x4_t d1 = vsubq_f32(vld1q_f32(xb + 4), vmu);
        float32x4_t d2 = vsubq_f32(vld1q_f32(xb + 8), vmu);
        float32x4_t d3 = vsubq_f32(vld1q_f32(xb + 12), vmu);
        float32x4_t d4 = vsubq_f32(vld1q_f32(xb + 16), vmu);
        float32x4_t d5 = vsubq_f32(vld1q_f32(xb + 20), vmu);
        float32x4_t d6 = vsubq_f32(vld1q_f32(xb + 24), vmu);
        float32x4_t d7 = vsubq_f32(vld1q_f32(xb + 28), vmu);
        a0 = vfmaq_f32(a0, d0, d0); a1 = vfmaq_f32(a1, d1, d1);
        a2 = vfmaq_f32(a2, d2, d2); a3 = vfmaq_f32(a3, d3, d3);
        a4 = vfmaq_f32(a4, d4, d4); a5 = vfmaq_f32(a5, d5, d5);
        a6 = vfmaq_f32(a6, d6, d6); a7 = vfmaq_f32(a7, d7, d7);
    }
    s16_0 = vaddq_f32(a0, a4); s16_1 = vaddq_f32(a1, a5);
    s16_2 = vaddq_f32(a2, a6); s16_3 = vaddq_f32(a3, a7);
    s4 = vaddq_f32(vaddq_f32(s16_0, s16_2), vaddq_f32(s16_1, s16_3));
    vst1q_f32(s4_arr, s4);
    float var_sum = (s4_arr[0] + s4_arr[2]) + (s4_arr[1] + s4_arr[3]);
    float inv_std = as_if_rsqrtf_cr_scalar(fmaf(var_sum, inv_d, eps));
    float32x4_t vinv = vdupq_n_f32(inv_std);
    for (size_t b = 0; b < n_blocks; b++) {
        const float *xb = x + 32 * b;
        const float *gb = gamma + 32 * b;
        const float *bb = beta + 32 * b;
        float *ob = out + 32 * b;
        for (int g = 0; g < 32; g += 4) {
            float32x4_t vn = vmulq_f32(vsubq_f32(vld1q_f32(xb + g), vmu), vinv);
            vst1q_f32(ob + g, vfmaq_f32(vld1q_f32(bb + g), vn, vld1q_f32(gb + g)));
        }
    }
#else
    as_if_layernorm32_scalar_row(out, x, gamma, beta, d, eps);
#endif
}

/* Portable strict-IEEE scalar reference for canonical 32-lane GroupNorm (NCHW layout).
 * Requires group_elems = (C / G) * HW to be a multiple of 32. */
static inline void as_if_groupnorm32_scalar_sample(float *restrict out,
                                                   const float *restrict x,
                                                   const float *restrict gamma,
                                                   const float *restrict beta,
                                                   size_t C, size_t G, size_t HW,
                                                   float eps) {
    size_t Cg = C / G;
    size_t group_elems = Cg * HW;
    size_t n_blocks = group_elems / 32;
    float inv_m = 1.0f / (float)group_elems;
    for (size_t g = 0; g < G; g++) {
        const float *xg = x + g * group_elems;
        float *og = out + g * group_elems;
        float acc[32];
        memset(acc, 0, sizeof(acc));
        for (size_t b = 0; b < n_blocks; b++) {
            const float *xb = xg + 32 * b;
            for (int k = 0; k < 32; k++) acc[k] = acc[k] + xb[k];
        }
        float mu = as_if_ln_tree_reduce32(acc) * inv_m;
        memset(acc, 0, sizeof(acc));
        for (size_t b = 0; b < n_blocks; b++) {
            const float *xb = xg + 32 * b;
            for (int k = 0; k < 32; k++) {
                float d = xb[k] - mu;
                acc[k] = fmaf(d, d, acc[k]);
            }
        }
        float inv_std = as_if_rsqrtf_cr_scalar(fmaf(as_if_ln_tree_reduce32(acc), inv_m, eps));
        for (size_t c = 0; c < Cg; c++) {
            float gc = gamma[g * Cg + c];
            float bc = beta[g * Cg + c];
            const float *xc = xg + c * HW;
            float *oc = og + c * HW;
            for (size_t s = 0; s < HW; s++)
                oc[s] = fmaf((xc[s] - mu) * inv_std, gc, bc);
        }
    }
}

/* Hardware-accelerated canonical 32-lane GroupNorm (uses ELF-proved Pass 1 & Pass 2
 * on x86-64, NEON on ARM64, identical bit-for-bit to as_if_groupnorm32_scalar_sample). */
static inline void as_if_groupnorm32_sample(float *restrict out,
                                            const float *restrict x,
                                            const float *restrict gamma,
                                            const float *restrict beta,
                                            size_t C, size_t G, size_t HW,
                                            float eps) {
    size_t Cg = C / G;
    size_t group_elems = Cg * HW;
    size_t n_blocks = group_elems / 32;
    float inv_m = 1.0f / (float)group_elems;
    for (size_t g = 0; g < G; g++) {
        const float *xg = x + g * group_elems;
        float *og = out + g * group_elems;
#if defined(__x86_64__)
        float acc[32] __attribute__((aligned(64)));
        memset(acc, 0, sizeof(acc));
        as_if_layernorm_sum32_loop(acc, xg, n_blocks);
        float mu = as_if_ln_tree_reduce32(acc) * inv_m;

        memset(acc, 0, sizeof(acc));
        as_if_layernorm_var32_loop(acc, xg, n_blocks, mu);
        float inv_std = as_if_rsqrtf_cr_scalar(fmaf(as_if_ln_tree_reduce32(acc), inv_m, eps));
#elif defined(__aarch64__)
        float32x4_t a0 = vdupq_n_f32(0.0f), a1 = vdupq_n_f32(0.0f);
        float32x4_t a2 = vdupq_n_f32(0.0f), a3 = vdupq_n_f32(0.0f);
        float32x4_t a4 = vdupq_n_f32(0.0f), a5 = vdupq_n_f32(0.0f);
        float32x4_t a6 = vdupq_n_f32(0.0f), a7 = vdupq_n_f32(0.0f);
        for (size_t b = 0; b < n_blocks; b++) {
            const float *xb = xg + 32 * b;
            a0 = vaddq_f32(a0, vld1q_f32(xb + 0));  a1 = vaddq_f32(a1, vld1q_f32(xb + 4));
            a2 = vaddq_f32(a2, vld1q_f32(xb + 8));  a3 = vaddq_f32(a3, vld1q_f32(xb + 12));
            a4 = vaddq_f32(a4, vld1q_f32(xb + 16)); a5 = vaddq_f32(a5, vld1q_f32(xb + 20));
            a6 = vaddq_f32(a6, vld1q_f32(xb + 24)); a7 = vaddq_f32(a7, vld1q_f32(xb + 28));
        }
        float32x4_t s16_0 = vaddq_f32(a0, a4), s16_1 = vaddq_f32(a1, a5);
        float32x4_t s16_2 = vaddq_f32(a2, a6), s16_3 = vaddq_f32(a3, a7);
        float32x4_t s4 = vaddq_f32(vaddq_f32(s16_0, s16_2), vaddq_f32(s16_1, s16_3));
        float s4_arr[4];
        vst1q_f32(s4_arr, s4);
        float mu = ((s4_arr[0] + s4_arr[2]) + (s4_arr[1] + s4_arr[3])) * inv_m;

        float32x4_t vmu = vdupq_n_f32(mu);
        a0 = a1 = a2 = a3 = a4 = a5 = a6 = a7 = vdupq_n_f32(0.0f);
        for (size_t b = 0; b < n_blocks; b++) {
            const float *xb = xg + 32 * b;
            float32x4_t d0 = vsubq_f32(vld1q_f32(xb + 0), vmu);
            float32x4_t d1 = vsubq_f32(vld1q_f32(xb + 4), vmu);
            float32x4_t d2 = vsubq_f32(vld1q_f32(xb + 8), vmu);
            float32x4_t d3 = vsubq_f32(vld1q_f32(xb + 12), vmu);
            float32x4_t d4 = vsubq_f32(vld1q_f32(xb + 16), vmu);
            float32x4_t d5 = vsubq_f32(vld1q_f32(xb + 20), vmu);
            float32x4_t d6 = vsubq_f32(vld1q_f32(xb + 24), vmu);
            float32x4_t d7 = vsubq_f32(vld1q_f32(xb + 28), vmu);
            a0 = vfmaq_f32(a0, d0, d0); a1 = vfmaq_f32(a1, d1, d1);
            a2 = vfmaq_f32(a2, d2, d2); a3 = vfmaq_f32(a3, d3, d3);
            a4 = vfmaq_f32(a4, d4, d4); a5 = vfmaq_f32(a5, d5, d5);
            a6 = vfmaq_f32(a6, d6, d6); a7 = vfmaq_f32(a7, d7, d7);
        }
        s16_0 = vaddq_f32(a0, a4); s16_1 = vaddq_f32(a1, a5);
        s16_2 = vaddq_f32(a2, a6); s16_3 = vaddq_f32(a3, a7);
        s4 = vaddq_f32(vaddq_f32(s16_0, s16_2), vaddq_f32(s16_1, s16_3));
        vst1q_f32(s4_arr, s4);
        float inv_std = as_if_rsqrtf_cr_scalar(
            fmaf((s4_arr[0] + s4_arr[2]) + (s4_arr[1] + s4_arr[3]), inv_m, eps));
#else
        float acc[32];
        memset(acc, 0, sizeof(acc));
        for (size_t b = 0; b < n_blocks; b++) {
            const float *xb = xg + 32 * b;
            for (int k = 0; k < 32; k++) acc[k] = acc[k] + xb[k];
        }
        float mu = as_if_ln_tree_reduce32(acc) * inv_m;
        memset(acc, 0, sizeof(acc));
        for (size_t b = 0; b < n_blocks; b++) {
            const float *xb = xg + 32 * b;
            for (int k = 0; k < 32; k++) {
                float d = xb[k] - mu;
                acc[k] = fmaf(d, d, acc[k]);
            }
        }
        float inv_std = as_if_rsqrtf_cr_scalar(fmaf(as_if_ln_tree_reduce32(acc), inv_m, eps));
#endif
        for (size_t c = 0; c < Cg; c++) {
            float gc = gamma[g * Cg + c];
            float bc = beta[g * Cg + c];
            const float *xc = xg + c * HW;
            float *oc = og + c * HW;
            size_t s = 0;
#if defined(__x86_64__) && defined(__AVX512F__)
            __m512 vmu = _mm512_set1_ps(mu);
            __m512 vinv = _mm512_set1_ps(inv_std);
            __m512 vgc = _mm512_set1_ps(gc);
            __m512 vbc = _mm512_set1_ps(bc);
            for (; s + 16 <= HW; s += 16) {
                __m512 vn = _mm512_mul_ps(_mm512_sub_ps(_mm512_loadu_ps(xc + s), vmu), vinv);
                _mm512_storeu_ps(oc + s, _mm512_fmadd_ps(vn, vgc, vbc));
            }
#elif defined(__aarch64__)
            float32x4_t vmu_c = vdupq_n_f32(mu);
            float32x4_t vinv_c = vdupq_n_f32(inv_std);
            float32x4_t vgc = vdupq_n_f32(gc);
            float32x4_t vbc = vdupq_n_f32(bc);
            for (; s + 4 <= HW; s += 4) {
                float32x4_t vn = vmulq_f32(vsubq_f32(vld1q_f32(xc + s), vmu_c), vinv_c);
                vst1q_f32(oc + s, vfmaq_f32(vbc, vn, vgc));
            }
#endif
            for (; s < HW; s++)
                oc[s] = fmaf((xc[s] - mu) * inv_std, gc, bc);
        }
    }
}

#endif
