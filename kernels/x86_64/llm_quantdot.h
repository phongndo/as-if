/* Bit-exact Q4_0 x Q8_0 Group-32 Quantized LLM Linear Projection
 * (AsIf/Optimizations/QuantDot.lean).
 *
 * Matches llama.cpp's exact Q4_0 nibble layout (lanes 0..15 in low nibbles,
 * lanes 16..31 in high nibbles, stored unsigned u = q + 8 in [0, 15]).
 *
 * Proved bit-exact across:
 *   - AMD Zen 5 AVX-512 VNNI (`_mm512_dpbusd_epi32` via `vnni_unsigned_bias_identity`)
 *   - Apple M5 Pro ARM64 SDOT (`vdotq_s32` via `intDot_append`)
 *   - AMD RDNA 2 Vulkan GPU (`kernels/vulkan/llm_q4_q8.spvasm`)
 *   - Apple M5 Pro Metal 4 GPU (`kernels/metal/asif_llm.metal`)
 */
#ifndef AS_IF_LLM_QUANTDOT_H
#define AS_IF_LLM_QUANTDOT_H

#include <stdint.h>
#include <stddef.h>
#include <string.h>

#if defined(__x86_64__) && defined(__AVX512VNNI__)
#include <immintrin.h>
#endif

#if defined(__aarch64__)
#include <arm_neon.h>
#endif

#pragma STDC FP_CONTRACT OFF

typedef struct {
    float scale;        /* block scale s_w */
    uint8_t qs[16];     /* 32 4-bit unsigned weights u = q + 8 (lo: 0..15, hi: 16..31) */
} AsIfQ4Block;          /* 20 bytes */

typedef struct {
    float scale;        /* block scale s_x */
    int32_t sum_q;      /* exact sum_{i=0}^{31} qs[i] (for VNNI bias subtraction) */
    int8_t qs[32];      /* 32 signed 8-bit activations */
} AsIfQ8Block;          /* 40 bytes */

/* Portable strict-IEEE scalar reference matching AsIf.QuantDot.q4q8DotRow bit-for-bit. */
static inline float as_if_q4_q8_dot_scalar(const AsIfQ4Block *restrict w,
                                           const AsIfQ8Block *restrict x,
                                           size_t n_blocks) {
    float acc = 0.0f;
    for (size_t b = 0; b < n_blocks; b++) {
        int32_t d = 0;
        const uint8_t *wq = w[b].qs;
        const int8_t *xq = x[b].qs;
        for (int j = 0; j < 16; j++) {
            int32_t w_lo = (int32_t)(wq[j] & 0x0Fu) - 8;
            int32_t w_hi = (int32_t)(wq[j] >> 4) - 8;
            d += w_lo * (int32_t)xq[j] + w_hi * (int32_t)xq[j + 16];
        }
        float prod_scale = w[b].scale * x[b].scale;
        acc = acc + (prod_scale * (float)d);
    }
    return acc;
}

/* Naive FP32 dequantize-then-dot baseline (to measure real rounding drift & speedup). */
static inline float as_if_q4_q8_dot_naive_f32(const AsIfQ4Block *restrict w,
                                              const AsIfQ8Block *restrict x,
                                              size_t n_blocks) {
    float acc = 0.0f;
    for (size_t b = 0; b < n_blocks; b++) {
        float sw = w[b].scale, sx = x[b].scale;
        const uint8_t *wq = w[b].qs;
        const int8_t *xq = x[b].qs;
        for (int j = 0; j < 16; j++) {
            float fw_lo = sw * (float)((int32_t)(wq[j] & 0x0Fu) - 8);
            float fx_lo = sx * (float)xq[j];
            acc = acc + fw_lo * fx_lo;
        }
        for (int j = 0; j < 16; j++) {
            float fw_hi = sw * (float)((int32_t)(wq[j] >> 4) - 8);
            float fx_hi = sx * (float)xq[j + 16];
            acc = acc + fw_hi * fx_hi;
        }
    }
    return acc;
}

/* Hardware-accelerated bit-exact Q4_0 x Q8_0 dot product! */
static inline float as_if_q4_q8_dot_fast(const AsIfQ4Block *restrict w,
                                         const AsIfQ8Block *restrict x,
                                         size_t n_blocks) {
#if defined(__x86_64__) && defined(__AVX512VNNI__) && defined(__AVX512VL__)
    /* Zen 5 AVX-512 VNNI: processes 2 blocks (64 weights) per VPDPBUSD!
     * Uses Lean-proved vnni_unsigned_bias_identity:
     *   dot(q_w, q_x) = dot(q_w + 8, q_x) - 8 * sum(q_x)  (exact in INT32!) */
    const __m256i mask0f = _mm256_set1_epi8(0x0F);
    float acc = 0.0f;
    size_t b = 0;
    for (; b + 2 <= n_blocks; b += 2) {
        /* Load 16 packed bytes for block b and block b+1 -> unpack to 64 unsigned uint8s */
        __m128i p0 = _mm_loadu_si128((const __m128i *)w[b].qs);
        __m128i p1 = _mm_loadu_si128((const __m128i *)w[b + 1].qs);
        __m256i u0 = _mm256_and_si256(
            _mm256_inserti128_si256(_mm256_castsi128_si256(p0), _mm_srli_epi16(p0, 4), 1), mask0f);
        __m256i u1 = _mm256_and_si256(
            _mm256_inserti128_si256(_mm256_castsi128_si256(p1), _mm_srli_epi16(p1, 4), 1), mask0f);
        __m512i wu = _mm512_inserti64x4(_mm512_castsi256_si512(u0), u1, 1);

        __m256i x0 = _mm256_loadu_si256((const __m256i *)x[b].qs);
        __m256i x1 = _mm256_loadu_si256((const __m256i *)x[b + 1].qs);
        __m512i xv = _mm512_inserti64x4(_mm512_castsi256_si512(x0), x1, 1);

        /* ONE single 512-bit VNNI instruction: 64 uint8 x int8 MACs -> 16 int32 lanes! */
        __m512i prod = _mm512_dpbusd_epi32(_mm512_setzero_si512(), wu, xv);
        /* Low 8 int32s sum to udot(block b), high 8 int32s sum to udot(block b+1) */
        __m256i lo = _mm512_castsi512_si256(prod);
        __m256i hi = _mm512_extracti64x4_epi64(prod, 1);
        /* Horizontal sum of 8 int32s each */
        __m128i s0 = _mm_add_epi32(_mm256_castsi256_si128(lo), _mm256_extracti128_si256(lo, 1));
        s0 = _mm_add_epi32(s0, _mm_shuffle_epi32(s0, 0x4E));
        s0 = _mm_add_epi32(s0, _mm_shuffle_epi32(s0, 0xB1));
        int32_t d0 = _mm_cvtsi128_si32(s0) - 8 * x[b].sum_q;

        __m128i s1 = _mm_add_epi32(_mm256_castsi256_si128(hi), _mm256_extracti128_si256(hi, 1));
        s1 = _mm_add_epi32(s1, _mm_shuffle_epi32(s1, 0x4E));
        s1 = _mm_add_epi32(s1, _mm_shuffle_epi32(s1, 0xB1));
        int32_t d1 = _mm_cvtsi128_si32(s1) - 8 * x[b + 1].sum_q;

        /* Exact canonical sequential block accumulation matching q4q8DotRow! */
        acc = acc + ((w[b].scale * x[b].scale) * (float)d0);
        acc = acc + ((w[b + 1].scale * x[b + 1].scale) * (float)d1);
    }
    for (; b < n_blocks; b++) {
        int32_t d = 0;
        for (int j = 0; j < 16; j++) {
            d += ((int32_t)(w[b].qs[j] & 0x0Fu) - 8) * (int32_t)x[b].qs[j]
               + ((int32_t)(w[b].qs[j] >> 4) - 8) * (int32_t)x[b].qs[j + 16];
        }
        acc = acc + ((w[b].scale * x[b].scale) * (float)d);
    }
    return acc;
#elif defined(__aarch64__) && defined(__ARM_FEATURE_DOTPROD)
    /* Apple M5 Pro ARM64 SDOT: native signed int8 x int8 -> int32 (vdotq_s32)! */
    const uint8x16_t mask0f = vdupq_n_u8(0x0F);
    const int8x16_t bias8 = vdupq_n_s8(8);
    float acc = 0.0f;
    for (size_t b = 0; b < n_blocks; b++) {
        uint8x16_t packed = vld1q_u8(w[b].qs);
        int8x16_t wlo = vsubq_s8(vreinterpretq_s8_u8(vandq_u8(packed, mask0f)), bias8);
        int8x16_t whi = vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8(packed, 4)), bias8);
        int8x16_t xlo = vld1q_s8(x[b].qs);
        int8x16_t xhi = vld1q_s8(x[b].qs + 16);
        int32x4_t acc32 = vdotq_s32(vdotq_s32(vdupq_n_s32(0), wlo, xlo), whi, xhi);
        int32_t d = vaddvq_s32(acc32);
        acc = acc + ((w[b].scale * x[b].scale) * (float)d);
    }
    return acc;
#else
    return as_if_q4_q8_dot_scalar(w, x, n_blocks);
#endif
}

/* 4-row tiled bit-exact Q4_0 x Q8_0 linear layer: computes M output rows for one Q8_0 token.
 * Processes 4 rows simultaneously, sharing X in vector registers and advancing all 4
 * independent canonical FP32 block accumulators in parallel via 4-lane vector add/mul —
 * 100% bit-for-bit identical to calling as_if_q4_q8_dot_scalar on every row! */
static inline void as_if_q4_q8_gemv_fast(const AsIfQ4Block *restrict W,
                                         const AsIfQ8Block *restrict x,
                                         float *restrict y,
                                         size_t M,
                                         size_t n_blocks) {
#if defined(__x86_64__) && defined(__AVX512VNNI__) && defined(__AVX512VL__)
    const __m256i mask0f = _mm256_set1_epi8(0x0F);
    const __m512i zero512 = _mm512_setzero_si512();
    size_t m = 0;
    for (; m + 4 <= M; m += 4) {
        const AsIfQ4Block *w0 = W + (m + 0) * n_blocks;
        const AsIfQ4Block *w1 = W + (m + 1) * n_blocks;
        const AsIfQ4Block *w2 = W + (m + 2) * n_blocks;
        const AsIfQ4Block *w3 = W + (m + 3) * n_blocks;
        __m128 acc = _mm_setzero_ps();
        size_t b = 0;
        for (; b + 2 <= n_blocks; b += 2) {
            /* Load 2 blocks (64 bytes) of X ONCE, reused across all 4 rows */
            __m256i x0 = _mm256_loadu_si256((const __m256i *)x[b].qs);
            __m256i x1 = _mm256_loadu_si256((const __m256i *)x[b + 1].qs);
            __m512i xv = _mm512_inserti64x4(_mm512_castsi256_si512(x0), x1, 1);

            /* Helper macro: unpack 2 Q4 blocks -> 64 uint8s -> VPDPBUSD -> 2x 8-lane int32 */
#define AS_IF_VNNI_ROW(wp, p_out) do { \
            __m128i p0_ = _mm_loadu_si128((const __m128i *)(wp)[b].qs); \
            __m128i p1_ = _mm_loadu_si128((const __m128i *)(wp)[b + 1].qs); \
            __m256i u0_ = _mm256_and_si256( \
                _mm256_inserti128_si256(_mm256_castsi128_si256(p0_), _mm_srli_epi16(p0_, 4), 1), mask0f); \
            __m256i u1_ = _mm256_and_si256( \
                _mm256_inserti128_si256(_mm256_castsi128_si256(p1_), _mm_srli_epi16(p1_, 4), 1), mask0f); \
            __m512i wu_ = _mm512_inserti64x4(_mm512_castsi256_si512(u0_), u1_, 1); \
            (p_out) = _mm512_dpbusd_epi32(zero512, wu_, xv); \
        } while (0)

            __m512i r0, r1, r2, r3;
            AS_IF_VNNI_ROW(w0, r0);
            AS_IF_VNNI_ROW(w1, r1);
            AS_IF_VNNI_ROW(w2, r2);
            AS_IF_VNNI_ROW(w3, r3);
#undef AS_IF_VNNI_ROW

            /* Fold 16 int32s -> 8 int32s per row (low 4 = block b, high 4 = block b+1)
             * Wait: in r_k, lanes 0..7 belong to block b, lanes 8..15 belong to block b+1!
             * Pairwise hadd inside each 256-bit half preserves block b (lo) and block b+1 (hi)! */
            __m256i r0_lo = _mm512_castsi512_si256(r0), r0_hi = _mm512_extracti64x4_epi64(r0, 1);
            __m256i r1_lo = _mm512_castsi512_si256(r1), r1_hi = _mm512_extracti64x4_epi64(r1, 1);
            __m256i r2_lo = _mm512_castsi512_si256(r2), r2_hi = _mm512_extracti64x4_epi64(r2, 1);
            __m256i r3_lo = _mm512_castsi512_si256(r3), r3_hi = _mm512_extracti64x4_epi64(r3, 1);

            /* Reduce 8 int32 -> 4 int32 per block by adding lower & upper 128-bit halves */
            __m128i a0 = _mm_add_epi32(_mm256_castsi256_si128(r0_lo), _mm256_extracti128_si256(r0_lo, 1));
            __m128i a1 = _mm_add_epi32(_mm256_castsi256_si128(r1_lo), _mm256_extracti128_si256(r1_lo, 1));
            __m128i a2 = _mm_add_epi32(_mm256_castsi256_si128(r2_lo), _mm256_extracti128_si256(r2_lo, 1));
            __m128i a3 = _mm_add_epi32(_mm256_castsi256_si128(r3_lo), _mm256_extracti128_si256(r3_lo, 1));
            /* Horizontal sum of 4 rows in parallel -> [sum(a0), sum(a1), sum(a2), sum(a3)] */
            __m128i t01 = _mm_hadd_epi32(a0, a1);
            __m128i t23 = _mm_hadd_epi32(a2, a3);
            __m128i d_b0 = _mm_sub_epi32(_mm_hadd_epi32(t01, t23), _mm_set1_epi32(8 * x[b].sum_q));

            __m128i b0 = _mm_add_epi32(_mm256_castsi256_si128(r0_hi), _mm256_extracti128_si256(r0_hi, 1));
            __m128i b1 = _mm_add_epi32(_mm256_castsi256_si128(r1_hi), _mm256_extracti128_si256(r1_hi, 1));
            __m128i b2 = _mm_add_epi32(_mm256_castsi256_si128(r2_hi), _mm256_extracti128_si256(r2_hi, 1));
            __m128i b3 = _mm_add_epi32(_mm256_castsi256_si128(r3_hi), _mm256_extracti128_si256(r3_hi, 1));
            __m128i u01 = _mm_hadd_epi32(b0, b1);
            __m128i u23 = _mm_hadd_epi32(b2, b3);
            __m128i d_b1 = _mm_sub_epi32(_mm_hadd_epi32(u01, u23), _mm_set1_epi32(8 * x[b + 1].sum_q));

            /* Exact canonical FP32 scale & sequential add for all 4 rows in parallel! */
            __m128 sw0 = _mm_set_ps(w3[b].scale, w2[b].scale, w1[b].scale, w0[b].scale);
            __m128 sx0 = _mm_set1_ps(x[b].scale);
            acc = _mm_add_ps(acc, _mm_mul_ps(_mm_mul_ps(sw0, sx0), _mm_cvtepi32_ps(d_b0)));

            __m128 sw1 = _mm_set_ps(w3[b + 1].scale, w2[b + 1].scale, w1[b + 1].scale, w0[b + 1].scale);
            __m128 sx1 = _mm_set1_ps(x[b + 1].scale);
            acc = _mm_add_ps(acc, _mm_mul_ps(_mm_mul_ps(sw1, sx1), _mm_cvtepi32_ps(d_b1)));
        }
        float tmp[4];
        _mm_storeu_ps(tmp, acc);
        for (; b < n_blocks; b++) {
            for (int r = 0; r < 4; r++) {
                const AsIfQ4Block *wr = W + (m + (size_t)r) * n_blocks + b;
                int32_t d = 0;
                for (int j = 0; j < 16; j++)
                    d += ((int32_t)(wr->qs[j] & 0x0Fu) - 8) * (int32_t)x[b].qs[j]
                       + ((int32_t)(wr->qs[j] >> 4) - 8) * (int32_t)x[b].qs[j + 16];
                tmp[r] = tmp[r] + ((wr->scale * x[b].scale) * (float)d);
            }
        }
        memcpy(y + m, tmp, 4 * sizeof(float));
    }
    for (; m < M; m++)
        y[m] = as_if_q4_q8_dot_fast(W + m * n_blocks, x, n_blocks);
#elif defined(__aarch64__) && defined(__ARM_FEATURE_DOTPROD)
    const uint8x16_t mask0f = vdupq_n_u8(0x0F);
    const int8x16_t bias8 = vdupq_n_s8(8);
    size_t m = 0;
    for (; m + 4 <= M; m += 4) {
        const AsIfQ4Block *w0 = W + (m + 0) * n_blocks;
        const AsIfQ4Block *w1 = W + (m + 1) * n_blocks;
        const AsIfQ4Block *w2 = W + (m + 2) * n_blocks;
        const AsIfQ4Block *w3 = W + (m + 3) * n_blocks;
        float32x4_t acc = vdupq_n_f32(0.0f);
        for (size_t b = 0; b < n_blocks; b++) {
            int8x16_t xlo = vld1q_s8(x[b].qs);
            int8x16_t xhi = vld1q_s8(x[b].qs + 16);
#define AS_IF_SDOT_ROW(wp, a_out) do { \
            uint8x16_t pk_ = vld1q_u8((wp)[b].qs); \
            int8x16_t wl_ = vsubq_s8(vreinterpretq_s8_u8(vandq_u8(pk_, mask0f)), bias8); \
            int8x16_t wh_ = vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8(pk_, 4)), bias8); \
            (a_out) = vdotq_s32(vdotq_s32(vdupq_n_s32(0), wl_, xlo), wh_, xhi); \
        } while (0)
            int32x4_t a0, a1, a2, a3;
            AS_IF_SDOT_ROW(w0, a0);
            AS_IF_SDOT_ROW(w1, a1);
            AS_IF_SDOT_ROW(w2, a2);
            AS_IF_SDOT_ROW(w3, a3);
#undef AS_IF_SDOT_ROW
            /* Pairwise horizontal sum of 4 rows in parallel via vpaddq_s32 */
            int32x4_t d4 = vpaddq_s32(vpaddq_s32(a0, a1), vpaddq_s32(a2, a3));
            float sw_arr[4] = { w0[b].scale, w1[b].scale, w2[b].scale, w3[b].scale };
            float32x4_t sw = vld1q_f32(sw_arr);
            float32x4_t sx = vdupq_n_f32(x[b].scale);
            acc = vaddq_f32(acc, vmulq_f32(vmulq_f32(sw, sx), vcvtq_f32_s32(d4)));
        }
        vst1q_f32(y + m, acc);
    }
    for (; m < M; m++)
        y[m] = as_if_q4_q8_dot_fast(W + m * n_blocks, x, n_blocks);
#else
    for (size_t m = 0; m < M; m++)
        y[m] = as_if_q4_q8_dot_fast(W + m * n_blocks, x, n_blocks);
#endif
}

#endif
