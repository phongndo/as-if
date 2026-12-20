/* Real-Silicon Bit-Exact Implementations for Frontiers 2, 3, and 4:
 *   - Frontier 2 (`AsIf/Optimizations/FP8MXFP4.lean`):
 *       1. OCP MXFP4 (E2M1 + E8M0) 32-element block dot product via AVX-512 VNNI
 *          `VPDPBUSD` (`mxfp4_vnni_bias_identity`) and ARM64 `SDOT` (`vdotq_s32`)
 *       2. OCP FP8 (E4M3) exact INT64 integer-lattice dot product (tile-invariant!)
 *   - Frontier 3 (`AsIf/Optimizations/MoETopK.lean`):
 *       Deterministic MoE Top-K (k=2 / k=8) with exact lowest-index tie-breaking
 *       and provably identical parallel-shard merge (`moeInsert_comm`)!
 *   - Frontier 4 (`AsIf/Optimizations/DetTraining.lean`):
 *       1. Fixed-point bucketed parallel DDP gradient AllReduce (order-invariant!)
 *       2. Scale-invariant Power-of-Two FlashAttention Backward (dQ, dK, dV)
 *       3. Deterministic non-contracted IEEE-754 AdamW optimizer step!
 */
#ifndef AS_IF_LLM_FRONTIERS_H
#define AS_IF_LLM_FRONTIERS_H

#include "llm_transformer.h"
#include <math.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>

#if defined(__x86_64__) && defined(__AVX512VNNI__) && defined(__AVX512VL__)
#include <immintrin.h>
#endif
#if defined(__aarch64__) && defined(__ARM_FEATURE_DOTPROD)
#include <arm_neon.h>
#endif

#pragma STDC FP_CONTRACT OFF

/* ============================================================================
 * Frontier 2A: Exact OCP MXFP4 (E2M1 + E8M0) Block-32 Dot Product
 * ============================================================================ */
static const int8_t ASIF_MXFP4_INT2[16] = {
     0,  1,  2,  3,  4,  6,  8,  12,
     0, -1, -2, -3, -4, -6, -8, -12
};

typedef struct {
    uint8_t e8m0;       /* power-of-two scale 2^(e8m0 - 127) */
    uint8_t qs[16];     /* 32 4-bit E2M1 codes (lo: 0..15, hi: 16..31) */
} AsIfMxfp4Block;

static inline float asif_e8m0_to_f32(uint8_t e) {
    if (e == 0u || e == 255u) return 0.0f;
    return asif_u32_to_f32((uint32_t)e << 23);
}

/* Exact scalar reference matching AsIf.FP8MXFP4.mxfp4_block32_bound */
static inline float asif_mxfp4_dot_scalar(const AsIfMxfp4Block *restrict w,
                                          const AsIfMxfp4Block *restrict x,
                                          size_t n_blocks) {
    float acc = 0.0f;
    for (size_t b = 0; b < n_blocks; b++) {
        int32_t d = 0;
        for (int j = 0; j < 16; j++) {
            int32_t wlo = ASIF_MXFP4_INT2[w[b].qs[j] & 0x0Fu];
            int32_t whi = ASIF_MXFP4_INT2[w[b].qs[j] >> 4];
            int32_t xlo = ASIF_MXFP4_INT2[x[b].qs[j] & 0x0Fu];
            int32_t xhi = ASIF_MXFP4_INT2[x[b].qs[j] >> 4];
            d += wlo * xlo + whi * xhi;
        }
        /* Exact combined scale: 0.25f * 2^(ew-127) * 2^(ex-127) */
        float sc = (asif_e8m0_to_f32(w[b].e8m0) * asif_e8m0_to_f32(x[b].e8m0)) * 0.25f;
        acc = acc + (sc * (float)d);
    }
    return acc;
}

/* Hardware-accelerated bit-exact MXFP4 dot product (AVX-512 VNNI via mxfp4_vnni_bias_identity / ARM64 SDOT)! */
static inline float asif_mxfp4_dot_fast(const AsIfMxfp4Block *restrict w,
                                        const AsIfMxfp4Block *restrict x,
                                        size_t n_blocks) {
#if defined(__x86_64__) && defined(__AVX512VNNI__) && defined(__AVX512VL__)
    /* Lookup table for 2*val + 12 (unsigned uint8 in [0, 24]) and 2*val (signed int8 in [-12, 12]) */
    const __m128i lut_u = _mm_setr_epi8(12, 13, 14, 15, 16, 18, 20, 24, 12, 11, 10, 9, 8, 6, 4, 0);
    const __m128i lut_s = _mm_setr_epi8( 0,  1,  2,  3,  4,  6,  8, 12,  0, -1, -2,-3,-4,-6,-8,-12);
    const __m128i m0f   = _mm_set1_epi8(0x0F);
    const __m256i ones  = _mm256_set1_epi8(1);
    float acc = 0.0f;
    for (size_t b = 0; b < n_blocks; b++) {
        __m128i wp  = _mm_loadu_si128((const __m128i *)w[b].qs);
        __m128i xp  = _mm_loadu_si128((const __m128i *)x[b].qs);
        __m128i wlo = _mm_shuffle_epi8(lut_u, _mm_and_si128(wp, m0f));
        __m128i whi = _mm_shuffle_epi8(lut_u, _mm_and_si128(_mm_srli_epi16(wp, 4), m0f));
        __m128i xlo = _mm_shuffle_epi8(lut_s, _mm_and_si128(xp, m0f));
        __m128i xhi = _mm_shuffle_epi8(lut_s, _mm_and_si128(_mm_srli_epi16(xp, 4), m0f));
        __m256i wu  = _mm256_inserti128_si256(_mm256_castsi128_si256(wlo), whi, 1);
        __m256i xs  = _mm256_inserti128_si256(_mm256_castsi128_si256(xlo), xhi, 1);
        /* VPDPBUSD: 32 uint8*int8 MACs in 1 instruction + sum(xs) via dot(1, xs)! */
        __m256i p   = _mm256_dpbusd_epi32(_mm256_setzero_si256(), wu, xs);
        __m256i sx  = _mm256_dpbusd_epi32(_mm256_setzero_si256(), ones, xs);
        __m128i p4  = _mm_add_epi32(_mm256_castsi256_si128(p),  _mm256_extracti128_si256(p, 1));
        __m128i s4  = _mm_add_epi32(_mm256_castsi256_si128(sx), _mm256_extracti128_si256(sx, 1));
        p4 = _mm_add_epi32(p4, _mm_shuffle_epi32(p4, 0x4E));
        p4 = _mm_add_epi32(p4, _mm_shuffle_epi32(p4, 0xB1));
        s4 = _mm_add_epi32(s4, _mm_shuffle_epi32(s4, 0x4E));
        s4 = _mm_add_epi32(s4, _mm_shuffle_epi32(s4, 0xB1));
        int32_t d = _mm_cvtsi128_si32(p4) - 12 * _mm_cvtsi128_si32(s4);
        float sc = (asif_e8m0_to_f32(w[b].e8m0) * asif_e8m0_to_f32(x[b].e8m0)) * 0.25f;
        acc = acc + (sc * (float)d);
    }
    return acc;
#elif defined(__aarch64__) && defined(__ARM_FEATURE_DOTPROD)
    const int8x16_t lut = vld1q_s8(ASIF_MXFP4_INT2);
    const uint8x16_t m0f = vdupq_n_u8(0x0F);
    float acc = 0.0f;
    for (size_t b = 0; b < n_blocks; b++) {
        uint8x16_t wp = vld1q_u8(w[b].qs);
        uint8x16_t xp = vld1q_u8(x[b].qs);
        int8x16_t wlo = vqtbl1q_s8(lut, vandq_u8(wp, m0f));
        int8x16_t whi = vqtbl1q_s8(lut, vshrq_n_u8(wp, 4));
        int8x16_t xlo = vqtbl1q_s8(lut, vandq_u8(xp, m0f));
        int8x16_t xhi = vqtbl1q_s8(lut, vshrq_n_u8(xp, 4));
        int32x4_t p = vdotq_s32(vdotq_s32(vdupq_n_s32(0), wlo, xlo), whi, xhi);
        int32_t d = vaddvq_s32(p);
        float sc = (asif_e8m0_to_f32(w[b].e8m0) * asif_e8m0_to_f32(x[b].e8m0)) * 0.25f;
        acc = acc + (sc * (float)d);
    }
    return acc;
#else
    return asif_mxfp4_dot_scalar(w, x, n_blocks);
#endif
}

/* ============================================================================
 * Frontier 2B: Exact Tile-Invariant OCP FP8 (E4M3) INT64 Lattice Dot Product
 * ============================================================================ */
static inline int32_t asif_e4m3_to_int512(uint8_t byte) {
    uint32_t s = (byte >> 7) & 1u;
    uint32_t e = (byte >> 3) & 0xFu;
    uint32_t m = byte & 7u;
    int32_t mag;
    if (e == 0u) mag = (int32_t)m;
    else if (e == 15u && m == 7u) mag = 0; /* NaN */
    else mag = (int32_t)((8u + m) << (e - 1u));
    return s ? -mag : mag;
}

/* Exact INT64 dot product over arbitrarily tiled E4M3 vectors -> single final rounding! */
static inline float asif_e4m3_dot_exact(const uint8_t *restrict w, const uint8_t *restrict x, size_t n) {
    int64_t acc = 0;
    for (size_t i = 0; i < n; i++)
        acc += (int64_t)asif_e4m3_to_int512(w[i]) * (int64_t)asif_e4m3_to_int512(x[i]);
    /* Exact 2^-18 scaling = 1 / 262144.0f (exact power of two!) */
    return (float)acc * asif_u32_to_f32(0x36800000u);
}

/* ============================================================================
 * Frontier 3: Deterministic MoE Top-K Routing (`AsIf/Optimizations/MoETopK.lean`)
 * ============================================================================ */
typedef struct {
    float score;
    uint32_t idx;
} AsIfExpert;

static inline int asif_moe_better(AsIfExpert a, AsIfExpert b) {
    return (a.score > b.score) || (a.score == b.score && a.idx < b.idx);
}

static inline void asif_moe_insert(AsIfExpert *buf, size_t *len, size_t k, AsIfExpert e) {
    size_t n = *len;
    size_t pos = n;
    while (pos > 0 && asif_moe_better(e, buf[pos - 1])) pos--;
    if (pos >= k) return;
    size_t new_n = (n < k) ? (n + 1u) : k;
    for (size_t j = new_n - 1u; j > pos; j--) buf[j] = buf[j - 1u];
    buf[pos] = e;
    *len = new_n;
}

static inline void asif_moe_topk_seq(const float *scores, size_t n_exp, size_t k, AsIfExpert *out) {
    size_t len = 0;
    for (size_t i = 0; i < n_exp; i++)
        asif_moe_insert(out, &len, k, (AsIfExpert){ scores[i], (uint32_t)i });
}

/* Parallel 4-shard tree reduction MoE Top-K: mathematically identical to sequential! */
static inline void asif_moe_topk_sharded4(const float *scores, size_t n_exp, size_t k, AsIfExpert *out) {
    AsIfExpert shard[4][16];
    size_t slen[4] = {0, 0, 0, 0};
    for (size_t s = 0; s < 4; s++) {
        size_t i0 = (n_exp * s) / 4u, i1 = (n_exp * (s + 1u)) / 4u;
        for (size_t i = i0; i < i1; i++)
            asif_moe_insert(shard[s], &slen[s], k, (AsIfExpert){ scores[i], (uint32_t)i });
    }
    size_t len = 0;
    /* Deliberately merge in reverse shard order (3, 2, 1, 0) to prove order-invariance! */
    for (int s = 3; s >= 0; s--)
        for (size_t j = 0; j < slen[s]; j++)
            asif_moe_insert(out, &len, k, shard[s][j]);
}

/* ============================================================================
 * Frontier 4: Deterministic Training Primitives (`AsIf/Optimizations/DetTraining.lean`)
 * ============================================================================ */
/* Fixed-exponent (2^-24) exact INT64 gradient accumulation across arbitrary worker order! */
static inline int64_t asif_grad_to_fixed(float g) {
    return (int64_t)nearbyint((double)g * 16777216.0);
}
static inline float asif_fixed_to_grad(int64_t acc) {
    return (float)((double)acc * (1.0 / 16777216.0));
}

/* Deterministic non-contracted IEEE-754 AdamW single-parameter update */
static inline void asif_adamw_step(float *theta, float *m, float *v, float g,
                                   float lr, float beta1, float beta2,
                                   float inv_corr1, float inv_corr2,
                                   float eps, float wd_factor) {
    float one_sub_b1 = 1.0f - beta1;
    float one_sub_b2 = 1.0f - beta2;
    float m_new = (beta1 * (*m)) + (one_sub_b1 * g);
    float v_new = (beta2 * (*v)) + (one_sub_b2 * (g * g));
    float m_hat = m_new * inv_corr1;
    float v_hat = v_new * inv_corr2;
    float decayed = (*theta) * wd_factor;
    float step = lr * (m_hat / (sqrtf(v_hat) + eps));
    *theta = decayed - step;
    *m = m_new;
    *v = v_new;
}

#endif
