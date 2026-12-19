/* Bit-exact 32-lane canonical LLM RMSNorm (AsIf/Optimizations/RMSNorm.lean,
 * AsIf/X86/RMSNorm.lean).
 *
 * Canonical specification (identical across Zen 5 AVX-512, AMD RDNA 2 Vulkan,
 * Apple M5 Pro ARM64 NEON, and Apple M5 Pro Metal 4 GPU):
 *   1. Pass 1: 32 parallel IEEE-754 FMA accumulators:
 *        acc[k] = fma(x[32*t + k], x[32*t + k], acc[k])  for k in 0..31
 *   2. Fixed 5-stage binary reduction tree (32 -> 16 -> 8 -> 4 -> 2 -> 1).
 *   3. inv_rms = 1.0f / sqrtf(fmaf(sum, inv_d, eps))   (exact IEEE-754 sqrt + div).
 *   4. Pass 2: y[i] = (x[i] * inv_rms) * w[i]          (strictly no FMA contraction).
 */
#ifndef AS_IF_LLM_RMSNORM_H
#define AS_IF_LLM_RMSNORM_H

#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(__aarch64__)
#include <arm_neon.h>
#endif

#pragma STDC FP_CONTRACT OFF

#ifdef __x86_64__
extern void as_if_rmsnorm_sq32_loop(float *acc32, const float *x, size_t n_blocks);
extern void as_if_rmsnorm_scale32_loop(float *out, const float *x, const float *w,
                                       size_t n_blocks, float inv_rms);
#endif

static inline float as_if_tree_reduce32(const float acc[32]) {
    float s16[16], s8[8], s4[4], s2[2];
    for (int i = 0; i < 16; i++) s16[i] = acc[i] + acc[i + 16];
    for (int i = 0; i < 8;  i++) s8[i]  = s16[i] + s16[i + 8];
    for (int i = 0; i < 4;  i++) s4[i]  = s8[i]  + s8[i + 4];
    for (int i = 0; i < 2;  i++) s2[i]  = s4[i]  + s4[i + 2];
    return s2[0] + s2[1];
}

/* Portable strict-IEEE scalar reference matching AsIf.RMSNorm.rmsNorm32Row bit-for-bit. */
static inline void as_if_rmsnorm32_scalar_row(float *restrict out,
                                              const float *restrict x,
                                              const float *restrict w,
                                              size_t d, float eps) {
    float acc[32];
    memset(acc, 0, sizeof(acc));
    size_t n_blocks = d / 32;
    for (size_t b = 0; b < n_blocks; b++) {
        const float *xb = x + 32 * b;
        for (int k = 0; k < 32; k++)
            acc[k] = fmaf(xb[k], xb[k], acc[k]);
    }
    float total = as_if_tree_reduce32(acc);
    float inv_d = 1.0f / (float)d;
    float inv_rms = 1.0f / sqrtf(fmaf(total, inv_d, eps));
    for (size_t i = 0; i < n_blocks * 32; i++)
        out[i] = (x[i] * inv_rms) * w[i];
}

/* Hardware-accelerated canonical 32-lane RMSNorm (AVX-512 ELF-proved on x86-64,
 * 8x NEON FMA on Apple Silicon ARM64, scalar fallback elsewhere). */
static inline void as_if_rmsnorm32_row(float *restrict out,
                                       const float *restrict x,
                                       const float *restrict w,
                                       size_t d, float eps) {
    size_t n_blocks = d / 32;
#if defined(__x86_64__)
    float acc[32] __attribute__((aligned(64)));
    memset(acc, 0, sizeof(acc));
    as_if_rmsnorm_sq32_loop(acc, x, n_blocks);
    float total = as_if_tree_reduce32(acc);
    float inv_d = 1.0f / (float)d;
    float inv_rms = 1.0f / sqrtf(fmaf(total, inv_d, eps));
    as_if_rmsnorm_scale32_loop(out, x, w, n_blocks, inv_rms);
#elif defined(__aarch64__)
    float32x4_t a0 = vdupq_n_f32(0.0f), a1 = vdupq_n_f32(0.0f);
    float32x4_t a2 = vdupq_n_f32(0.0f), a3 = vdupq_n_f32(0.0f);
    float32x4_t a4 = vdupq_n_f32(0.0f), a5 = vdupq_n_f32(0.0f);
    float32x4_t a6 = vdupq_n_f32(0.0f), a7 = vdupq_n_f32(0.0f);
    for (size_t b = 0; b < n_blocks; b++) {
        const float *xb = x + 32 * b;
        float32x4_t v0 = vld1q_f32(xb + 0),  v1 = vld1q_f32(xb + 4);
        float32x4_t v2 = vld1q_f32(xb + 8),  v3 = vld1q_f32(xb + 12);
        float32x4_t v4 = vld1q_f32(xb + 16), v5 = vld1q_f32(xb + 20);
        float32x4_t v6 = vld1q_f32(xb + 24), v7 = vld1q_f32(xb + 28);
        a0 = vfmaq_f32(a0, v0, v0); a1 = vfmaq_f32(a1, v1, v1);
        a2 = vfmaq_f32(a2, v2, v2); a3 = vfmaq_f32(a3, v3, v3);
        a4 = vfmaq_f32(a4, v4, v4); a5 = vfmaq_f32(a5, v5, v5);
        a6 = vfmaq_f32(a6, v6, v6); a7 = vfmaq_f32(a7, v7, v7);
    }
    /* Exact 5-stage binary reduction tree: (0..15)+(16..31) -> ... -> 1 */
    float32x4_t s16_0 = vaddq_f32(a0, a4), s16_1 = vaddq_f32(a1, a5);
    float32x4_t s16_2 = vaddq_f32(a2, a6), s16_3 = vaddq_f32(a3, a7);
    float32x4_t s8_0  = vaddq_f32(s16_0, s16_2), s8_1 = vaddq_f32(s16_1, s16_3);
    float32x4_t s4    = vaddq_f32(s8_0, s8_1);
    float s4_arr[4];
    vst1q_f32(s4_arr, s4);
    float total = (s4_arr[0] + s4_arr[2]) + (s4_arr[1] + s4_arr[3]);
    float inv_d = 1.0f / (float)d;
    float inv_rms = 1.0f / sqrtf(fmaf(total, inv_d, eps));
    float32x4_t vinv = vdupq_n_f32(inv_rms);
    for (size_t b = 0; b < n_blocks; b++) {
        const float *xb = x + 32 * b;
        const float *wb = w + 32 * b;
        float *ob = out + 32 * b;
        for (int g = 0; g < 32; g += 4) {
            float32x4_t vx = vld1q_f32(xb + g);
            float32x4_t vw = vld1q_f32(wb + g);
            vst1q_f32(ob + g, vmulq_f32(vmulq_f32(vx, vinv), vw));
        }
    }
#else
    as_if_rmsnorm32_scalar_row(out, x, w, d, eps);
#endif
}

#endif
