/* Bit-Exact End-to-End Llama-3 Transformer Layer (AsIf/Optimizations/TransformerBlock.lean).
 *
 * Composes all formally verified primitives into a complete single-layer decoder:
 *   1. Pre-Attention 32-Lane Canonical RMSNorm (Zen 5 proved ELF / ARM64 NEON)
 *   2. OCP Microscaling E8M0 Power-of-Two Dynamic Q8_0 Quantization (zero fdiv!)
 *   3. Q4_0 x Q8_0 Q-Projection (Zen 5 AVX-512 VNNI / ARM64 SDOT)
 *   4. Multi-Head Scale-Invariant Power-of-Two Online FlashAttention (zero FP64!)
 *   5. Q4_0 x Q8_0 O-Projection + Canonical Residual Add
 *   6. Post-Attention 32-Lane Canonical RMSNorm + E8M0 Quantization
 *   7. SwiGLU FFN (Gate/Up Q4_0 x Q8_0, polynomial SiLU, Down Q4_0 x Q8_0) + Residual
 *   8. LM-Head Q4_0 x Q8_0 + Deterministic Greedy Argmax Token Selection
 *
 * Produces BIT-FOR-BIT IDENTICAL hidden states, logits, and greedy next-token IDs
 * across Zen 5 AVX-512 VNNI, AMD RDNA 2 Vulkan GPU, Apple M5 Pro ARM64 SDOT, and
 * Apple M5 Pro Metal 4 GPU — with 0 bit diffs between B=1 decode and B=16 prefill!
 */
#ifndef AS_IF_LLM_TRANSFORMER_H
#define AS_IF_LLM_TRANSFORMER_H

#include "llm_rmsnorm.h"
#include "llm_quantdot.h"
#include <math.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>

#pragma STDC FP_CONTRACT OFF

static inline uint32_t asif_f32_to_u32(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static inline float    asif_u32_to_f32(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

/* Exact power-of-two scale-down matching AsIf.OnlineSoftmax.scaleDown / ldexpf(x, -s). */
static inline float asif_scale_pow2_down(float x, int s) {
    if (s <= 0) return x;
    if (s >= 254) return ((asif_f32_to_u32(x) & 0x80000000u) != 0u) ? -0.0f : 0.0f;
    return ldexpf(x, -s);
}

/* Exact 7th-order minimax exp2(f) on [-0.5, 0.5] (shared bit-for-bit across all 4 silicons!). */
static inline float asif_exp2_poly_f32(float f) {
    const float c7 = asif_u32_to_f32(0x377febc9u);
    const float c6 = asif_u32_to_f32(0x39218499u);
    const float c5 = asif_u32_to_f32(0x3aaec3ffu);
    const float c4 = asif_u32_to_f32(0x3c1d955bu);
    const float c3 = asif_u32_to_f32(0x3d635847u);
    const float c2 = asif_u32_to_f32(0x3e75fdf0u);
    const float c1 = asif_u32_to_f32(0x3f317218u);
    float f2  = f * f;
    float p23 = fmaf(c3, f, c2);
    float p45 = fmaf(c5, f, c4);
    float p67 = fmaf(c7, f, c6);
    float p47 = fmaf(p67, f2, p45);
    float p27 = fmaf(p47, f2, p23);
    return fmaf(fmaf(p27, f, c1), f, 1.0f);
}

/* Cross-silicon bit-exact sincos(theta) using pure IEEE-754 Cody-Waite reduction
 * + minimax polynomial (ZERO vendor sinf/cosf calls -> 0 bit diffs across all 4 silicons!). */
static inline void asif_sincos_f32(float theta, float *out_c, float *out_s) {
    const float inv_pio2 = asif_u32_to_f32(0x3f22f983u); /* 2 / pi */
    const float pio2_hi  = asif_u32_to_f32(0x3fc90f80u); /* exact 17-bit pi/2 */
    const float pio2_lo  = asif_u32_to_f32(0x37354443u); /* remainder */
    const float s1 = asif_u32_to_f32(0xbe2aaaaau);       /* -1/6 */
    const float s2 = asif_u32_to_f32(0x3c088889u);       /*  1/120 */
    const float s3 = asif_u32_to_f32(0xb9500d01u);       /* -1/5040 */
    const float c2 = asif_u32_to_f32(0x3d2aaaabu);       /*  1/24 */
    const float c3 = asif_u32_to_f32(0xbab60b61u);       /* -1/720 */

    float kf = nearbyintf(theta * inv_pio2);
    int32_t k = (int32_t)kf;
    float r = (theta - kf * pio2_hi) - kf * pio2_lo;
    float r2 = r * r;
    float sin_r = r + r * (r2 * (s1 + r2 * (s2 + r2 * s3)));
    float cos_r = 1.0f + r2 * (-0.5f + r2 * (c2 + r2 * c3));
    uint32_t q = (uint32_t)k & 3u;
    if (q == 0u)      { *out_c =  cos_r; *out_s =  sin_r; }
    else if (q == 1u) { *out_c = -sin_r; *out_s =  cos_r; }
    else if (q == 2u) { *out_c = -cos_r; *out_s = -sin_r; }
    else              { *out_c =  sin_r; *out_s = -cos_r; }
}

/* Exact RoPE frequency theta = base^(-2j/64) via shared asif_exp2_poly_f32!
 * neg_step_bits = binary32(-log2(base) / 32):
 *   base =  10000.0 -> 0xbed49a78u
 *   base = 100000.0 -> 0xbf04e08bu (SmolLM2-135M) */
static inline float asif_rope_inv_freq_base(uint32_t j, uint32_t neg_step_bits) {
    const float neg_step = asif_u32_to_f32(neg_step_bits);
    float y = (float)j * neg_step;
    float nf = floorf(y + 0.5f);
    int n = (int)nf;
    return ldexpf(asif_exp2_poly_f32(y - nf), n);
}

static inline float asif_rope_inv_freq(uint32_t j) {
    return asif_rope_inv_freq_base(j, 0xbed49a78u);
}

/* Precompute exact RoPE inverse frequencies (once per model/batch). */
static inline void asif_rope_precompute_inv_freq(float inv_freq[32], uint32_t neg_step_bits) {
    for (uint32_t j = 0; j < 32; j++)
        inv_freq[j] = asif_rope_inv_freq_base(j, neg_step_bits);
}

/* Precompute exact RoPE (cos, sin) table for a single position `pos` (reused across all layers & heads!). */
static inline void asif_rope_precompute_pos(float cos32[32], float sin32[32],
                                            uint32_t pos, const float inv_freq[32]) {
    float p = (float)pos;
    for (uint32_t j = 0; j < 32; j++)
        asif_sincos_f32(p * inv_freq[j], &cos32[j], &sin32[j]);
}

/* Apply precomputed bit-exact non-contracted RoPE (cos32, sin32) across all n_heads (d_head = 64). */
static inline void asif_rope_apply_table(float *restrict vec, size_t n_heads,
                                         const float cos32[32], const float sin32[32]) {
    for (size_t h = 0; h < n_heads; h++) {
        float *vh = vec + h * 64;
        for (uint32_t j = 0; j < 32; j++) {
            float c = cos32[j], s = sin32[j];
            float x0 = vh[2u * j];
            float x1 = vh[2u * j + 1u];
            vh[2u * j]      = (x0 * c) - (x1 * s);
            vh[2u * j + 1u] = (x0 * s) + (x1 * c);
        }
    }
}

/* Canonical non-contracted Bit-Exact RoPE rotation across all n_heads (d_head = 64). */
static inline void asif_rope_apply_base(float *restrict vec, size_t n_heads,
                                        uint32_t pos, uint32_t neg_step_bits) {
    float inv_freq[32], cos32[32], sin32[32];
    asif_rope_precompute_inv_freq(inv_freq, neg_step_bits);
    asif_rope_precompute_pos(cos32, sin32, pos, inv_freq);
    asif_rope_apply_table(vec, n_heads, cos32, sin32);
}

static inline void asif_rope_apply(float *restrict vec, size_t n_heads, uint32_t pos) {
    asif_rope_apply_base(vec, n_heads, pos, 0xbed49a78u);
}

/* Cross-silicon bit-exact sigmoid(x) = 1 / (1 + exp(-x)) using asif_exp2_poly_f32
 * (zero vendor libm expf() calls -> 0 bit diffs across glibc, macOS, RDNA 2, Metal 4!). */
static inline float asif_sigmoid_poly_f32(float x) {
    const float log2e = asif_u32_to_f32(0x3fb8aa3bu);
    float y = (-x) * log2e;
    if (y >= 88.0f) return 0.0f;
    if (y <= -25.0f) return 1.0f;
    float nf = floorf(y + 0.5f);
    int n = (int)nf;
    float p = asif_exp2_poly_f32(y - nf);
    float e = ldexpf(p, n);
    return 1.0f / (1.0f + e);
}

/* OCP Microscaling E8M0 Power-of-Two Dynamic Q8_0 Quantization (group size 32).
 * Zero FP32 division: scale = 2^(e - 6), inv_scale = 2^(6 - e) (exact exponent shift!). */
static inline void asif_e8m0_quantize_q8(const float *restrict x,
                                         AsIfQ8Block *restrict out,
                                         size_t n_blocks) {
#if defined(__x86_64__) && defined(__AVX512F__)
    const __m512i v_absm = _mm512_set1_epi32(0x7FFFFFFF);
    const __m512i v_p127 = _mm512_set1_epi32(127);
    const __m512i v_m127 = _mm512_set1_epi32(-127);
    for (size_t b = 0; b < n_blocks; b++) {
        const float *xb = x + b * 32;
        __m512 f0 = _mm512_loadu_ps(xb);
        __m512 f1 = _mm512_loadu_ps(xb + 16);
        __m512i a0 = _mm512_and_si512(_mm512_castps_si512(f0), v_absm);
        __m512i a1 = _mm512_and_si512(_mm512_castps_si512(f1), v_absm);
        uint32_t amax_u = (uint32_t)_mm512_reduce_max_epu32(_mm512_max_epu32(a0, a1));
        if (amax_u < 0x00800000u || amax_u >= 0x7F800000u) {
            out[b].scale = 0.0f;
            out[b].sum_q = 0;
            memset(out[b].qs, 0, 32);
            continue;
        }
        uint32_t be = (amax_u >> 23) & 0xFFu;
        if (be < 7u) be = 7u;
        if (be > 247u) be = 247u;
        uint32_t s_exp = be - 6u;
        out[b].scale = asif_u32_to_f32(s_exp << 23);
        __m512 vinv = _mm512_set1_ps(asif_u32_to_f32((254u - s_exp) << 23));
        __m512i q0 = _mm512_cvt_roundps_epi32(_mm512_mul_ps(f0, vinv), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
        __m512i q1 = _mm512_cvt_roundps_epi32(_mm512_mul_ps(f1, vinv), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
        q0 = _mm512_min_epi32(v_p127, _mm512_max_epi32(v_m127, q0));
        q1 = _mm512_min_epi32(v_p127, _mm512_max_epi32(v_m127, q1));
        _mm_storeu_si128((__m128i *)out[b].qs, _mm512_cvtepi32_epi8(q0));
        _mm_storeu_si128((__m128i *)(out[b].qs + 16), _mm512_cvtepi32_epi8(q1));
        out[b].sum_q = _mm512_reduce_add_epi32(_mm512_add_epi32(q0, q1));
    }
#else
    for (size_t b = 0; b < n_blocks; b++) {
        const float *xb = x + b * 32;
        uint32_t amax_u = 0u;
        for (int i = 0; i < 32; i++) {
            uint32_t au = asif_f32_to_u32(xb[i]) & 0x7FFFFFFFu;
            if (au > amax_u) amax_u = au;
        }
        if (amax_u < 0x00800000u || amax_u >= 0x7F800000u) {
            out[b].scale = 0.0f;
            out[b].sum_q = 0;
            memset(out[b].qs, 0, 32);
            continue;
        }
        uint32_t be = (amax_u >> 23) & 0xFFu;
        if (be < 7u) be = 7u;
        if (be > 247u) be = 247u;
        uint32_t s_exp = be - 6u;
        out[b].scale = asif_u32_to_f32(s_exp << 23);
        float inv_scale = asif_u32_to_f32((254u - s_exp) << 23);
        int32_t sum = 0;
        for (int i = 0; i < 32; i++) {
            float v = xb[i] * inv_scale;
            int32_t q = (int32_t)nearbyintf(v);
            if (q > 127) q = 127;
            if (q < -127) q = -127;
            out[b].qs[i] = (int8_t)q;
            sum += q;
        }
        out[b].sum_q = sum;
    }
#endif
}

/* Fixed 64-lane binary reduction tree for head_dim=64 Q*K dot product (0 diffs across 4 silicons!). */
static inline float asif_dot_tree64(const float *restrict a, const float *restrict b) {
#if defined(__x86_64__) && defined(__AVX512F__)
    __m512 p0 = _mm512_mul_ps(_mm512_loadu_ps(a),      _mm512_loadu_ps(b));
    __m512 p1 = _mm512_mul_ps(_mm512_loadu_ps(a + 16), _mm512_loadu_ps(b + 16));
    __m512 p2 = _mm512_mul_ps(_mm512_loadu_ps(a + 32), _mm512_loadu_ps(b + 32));
    __m512 p3 = _mm512_mul_ps(_mm512_loadu_ps(a + 48), _mm512_loadu_ps(b + 48));
    __m512 r16 = _mm512_add_ps(_mm512_add_ps(p0, p2), _mm512_add_ps(p1, p3));
    __m256 r8  = _mm256_add_ps(_mm512_castps512_ps256(r16), _mm512_extractf32x8_ps(r16, 1));
    __m128 r4  = _mm_add_ps(_mm256_castps256_ps128(r8), _mm256_extractf128_ps(r8, 1));
    __m128 r2  = _mm_add_ps(r4, _mm_movehl_ps(r4, r4));
    __m128 r1  = _mm_add_ss(r2, _mm_shuffle_ps(r2, r2, 1));
    return _mm_cvtss_f32(r1);
#else
    float p[64];
    for (int i = 0; i < 64; i++) p[i] = a[i] * b[i];
    for (int stride = 32; stride >= 1; stride >>= 1)
        for (int i = 0; i < stride; i++) p[i] = p[i] + p[i + stride];
    return p[0];
#endif
}

static inline float asif_tree16_sum(const float v[16]) {
    float a0 = v[0] + v[8],  a1 = v[1] + v[9],  a2 = v[2] + v[10], a3 = v[3] + v[11];
    float a4 = v[4] + v[12], a5 = v[5] + v[13], a6 = v[6] + v[14], a7 = v[7] + v[15];
    float b0 = a0 + a4, b1 = a1 + a5, b2 = a2 + a6, b3 = a3 + a7;
    return (b0 + b2) + (b1 + b3);
}

/* Multi-Head 1-Pass Scale-Invariant Power-of-Two Online FlashAttention (d_head = 64, tile = 16).
 * Matches AsIf.OnlineSoftmax.online_pow2_eq_twopass bit-for-bit across all 4 silicons! */
static inline void asif_mha_pow2_online(const float *restrict q,
                                        const float *restrict K,
                                        const float *restrict V,
                                        float *restrict out,
                                        size_t n_heads,
                                        size_t t_kv) {
    const float inv_sqrt_d = 0.125f; /* 1 / sqrt(64) = 2^-3, exact! */
    const float log2e = asif_u32_to_f32(0x3fb8aa3bu);
    for (size_t h = 0; h < n_heads; h++) {
        const float *qh = q + h * 64;
        const float *Kh = K + h * t_kv * 64;
        const float *Vh = V + h * t_kv * 64;
        float *oh = out + h * 64;

        int run_e = 0;
        float denom = 0.0f;
        float acc[64];
        memset(acc, 0, sizeof(acc));

        for (size_t c = 0; c < t_kv; c += 16) {
            int tn[16];
            float tw[16];
            int ce = -1000000;
            for (int k = 0; k < 16; k++) {
                float sc = asif_dot_tree64(qh, Kh + (c + (size_t)k) * 64) * inv_sqrt_d;
                float t = sc * log2e;
                float nf = floorf(t + 0.5f);
                tn[k] = (int)nf;
                tw[k] = asif_exp2_poly_f32(t - nf);
                if (k == 0 || tn[k] > ce) ce = tn[k];
            }
            for (int k = 0; k < 16; k++)
                tw[k] = asif_scale_pow2_down(tw[k], ce - tn[k]);
            float csum = asif_tree16_sum(tw);

            float tile_o[64];
            for (int j = 0; j < 64; j++) {
                float v[16];
                for (int k = 0; k < 16; k++)
                    v[k] = tw[k] * Vh[(c + (size_t)k) * 64 + (size_t)j];
                tile_o[j] = asif_tree16_sum(v);
            }

            if (c == 0) {
                run_e = ce;
                denom = csum;
                memcpy(acc, tile_o, sizeof(acc));
            } else if (ce > run_e) {
                int sh = ce - run_e;
                denom = asif_scale_pow2_down(denom, sh) + csum;
                for (int j = 0; j < 64; j++)
                    acc[j] = asif_scale_pow2_down(acc[j], sh) + tile_o[j];
                run_e = ce;
            } else {
                int sh = run_e - ce;
                denom = denom + asif_scale_pow2_down(csum, sh);
                for (int j = 0; j < 64; j++)
                    acc[j] = acc[j] + asif_scale_pow2_down(tile_o[j], sh);
            }
        }
        float inv_den = 1.0f / denom;
        for (int j = 0; j < 64; j++) oh[j] = acc[j] * inv_den;
    }
}

/* Causal live-KV-cache GQA version of Multi-Head 1-Pass Power-of-Two Online FlashAttention:
 * attends over exact active prefix [0 .. cur_len - 1] inside a pre-allocated cache
 * of stride max_t with GQA mapping kv_h = h / (n_heads / n_heads_kv). */
static inline void asif_mha_pow2_causal_gqa(const float *restrict q,
                                            const float *restrict K,
                                            const float *restrict V,
                                            float *restrict out,
                                            size_t n_heads,
                                            size_t n_heads_kv,
                                            size_t max_t,
                                            size_t cur_len) {
    const float inv_sqrt_d = 0.125f;
    const float log2e = asif_u32_to_f32(0x3fb8aa3bu);
    size_t t_tiles = (cur_len + 15u) & ~(size_t)15u;
    size_t group = n_heads / n_heads_kv;
    for (size_t h = 0; h < n_heads; h++) {
        size_t kvh = h / group;
        const float *qh = q + h * 64;
        const float *Kh = K + kvh * max_t * 64;
        const float *Vh = V + kvh * max_t * 64;
        float *oh = out + h * 64;

        int run_e = 0;
        float denom = 0.0f;
        float acc[64];
        memset(acc, 0, sizeof(acc));

        for (size_t c = 0; c < t_tiles; c += 16) {
            int tn[16];
            float tw[16];
            int ce = -1000000;
#if defined(__x86_64__) && defined(__AVX512F__)
            float scs[16];
            __mmask16 m_act = 0;
            for (int k = 0; k < 16; k++) {
                if (c + (size_t)k < cur_len) {
                    scs[k] = asif_dot_tree64(qh, Kh + (c + (size_t)k) * 64) * inv_sqrt_d;
                    m_act |= (__mmask16)(1u << k);
                } else {
                    scs[k] = 0.0f;
                }
            }
            const __m512 v_log2e = _mm512_set1_ps(log2e);
            const __m512 v_half  = _mm512_set1_ps(0.5f);
            const __m512 c7 = _mm512_set1_ps(asif_u32_to_f32(0x377febc9u));
            const __m512 c6 = _mm512_set1_ps(asif_u32_to_f32(0x39218499u));
            const __m512 c5 = _mm512_set1_ps(asif_u32_to_f32(0x3aaec3ffu));
            const __m512 c4 = _mm512_set1_ps(asif_u32_to_f32(0x3c1d955bu));
            const __m512 c3 = _mm512_set1_ps(asif_u32_to_f32(0x3d635847u));
            const __m512 c2 = _mm512_set1_ps(asif_u32_to_f32(0x3e75fdf0u));
            const __m512 c1 = _mm512_set1_ps(asif_u32_to_f32(0x3f317218u));
            __m512 vt   = _mm512_mul_ps(_mm512_loadu_ps(scs), v_log2e);
            __m512 vnf  = _mm512_roundscale_ps(_mm512_add_ps(vt, v_half), _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC);
            __m512i vtn = _mm512_mask_blend_epi32(m_act, _mm512_set1_epi32(-1000000), _mm512_cvttps_epi32(vnf));
            ce = _mm512_reduce_max_epi32(vtn);
            __m512 vf   = _mm512_sub_ps(vt, vnf);
            __m512 vf2  = _mm512_mul_ps(vf, vf);
            __m512 p23  = _mm512_fmadd_ps(c3, vf, c2);
            __m512 p45  = _mm512_fmadd_ps(c5, vf, c4);
            __m512 p67  = _mm512_fmadd_ps(c7, vf, c6);
            __m512 p47  = _mm512_fmadd_ps(p67, vf2, p45);
            __m512 p27  = _mm512_fmadd_ps(p47, vf2, p23);
            __m512 vtw  = _mm512_fmadd_ps(_mm512_fmadd_ps(p27, vf, c1), vf, _mm512_set1_ps(1.0f));
            __m512i vsh = _mm512_sub_epi32(_mm512_set1_epi32(ce), vtn);
            __m512 vneg_sh = _mm512_cvtepi32_ps(_mm512_sub_epi32(_mm512_setzero_si512(), vsh));
            vtw = _mm512_scalef_ps(vtw, vneg_sh);
            vtw = _mm512_maskz_mov_ps(m_act, vtw);
            _mm512_storeu_ps(tw, vtw);
            (void)tn;
#else
            for (int k = 0; k < 16; k++) {
                if (c + (size_t)k < cur_len) {
                    float sc = asif_dot_tree64(qh, Kh + (c + (size_t)k) * 64) * inv_sqrt_d;
                    float t = sc * log2e;
                    float nf = floorf(t + 0.5f);
                    tn[k] = (int)nf;
                    tw[k] = asif_exp2_poly_f32(t - nf);
                    if (tn[k] > ce) ce = tn[k];
                } else {
                    tn[k] = -1000000;
                    tw[k] = 0.0f;
                }
            }
            for (int k = 0; k < 16; k++) {
                if (c + (size_t)k < cur_len)
                    tw[k] = asif_scale_pow2_down(tw[k], ce - tn[k]);
            }
#endif
            float csum = asif_tree16_sum(tw);

            float tile_o[64];
#if defined(__x86_64__) && defined(__AVX512F__)
            for (int j = 0; j < 64; j += 16) {
                __m512 v[16];
                for (int k = 0; k < 16; k++) {
                    if (c + (size_t)k < cur_len)
                        v[k] = _mm512_mul_ps(_mm512_set1_ps(tw[k]), _mm512_loadu_ps(Vh + (c + (size_t)k) * 64 + (size_t)j));
                    else
                        v[k] = _mm512_setzero_ps();
                }
                __m512 a0 = _mm512_add_ps(v[0], v[8]),  a1 = _mm512_add_ps(v[1], v[9]);
                __m512 a2 = _mm512_add_ps(v[2], v[10]), a3 = _mm512_add_ps(v[3], v[11]);
                __m512 a4 = _mm512_add_ps(v[4], v[12]), a5 = _mm512_add_ps(v[5], v[13]);
                __m512 a6 = _mm512_add_ps(v[6], v[14]), a7 = _mm512_add_ps(v[7], v[15]);
                __m512 b0 = _mm512_add_ps(a0, a4), b1 = _mm512_add_ps(a1, a5);
                __m512 b2 = _mm512_add_ps(a2, a6), b3 = _mm512_add_ps(a3, a7);
                _mm512_storeu_ps(tile_o + j, _mm512_add_ps(_mm512_add_ps(b0, b2), _mm512_add_ps(b1, b3)));
            }
#else
            for (int j = 0; j < 64; j++) {
                float v[16];
                for (int k = 0; k < 16; k++)
                    v[k] = (c + (size_t)k < cur_len)
                        ? (tw[k] * Vh[(c + (size_t)k) * 64 + (size_t)j])
                        : 0.0f;
                tile_o[j] = asif_tree16_sum(v);
            }
#endif

            if (c == 0) {
                run_e = ce;
                denom = csum;
                memcpy(acc, tile_o, sizeof(acc));
            } else if (ce > run_e) {
                int sh = ce - run_e;
                denom = asif_scale_pow2_down(denom, sh) + csum;
#if defined(__x86_64__) && defined(__AVX512F__)
                __m512 vsh = _mm512_set1_ps((float)(-sh));
                for (int j = 0; j < 64; j += 16)
                    _mm512_storeu_ps(acc + j, _mm512_add_ps(_mm512_scalef_ps(_mm512_loadu_ps(acc + j), vsh), _mm512_loadu_ps(tile_o + j)));
#else
                for (int j = 0; j < 64; j++)
                    acc[j] = asif_scale_pow2_down(acc[j], sh) + tile_o[j];
#endif
                run_e = ce;
            } else {
                int sh = run_e - ce;
                denom = denom + asif_scale_pow2_down(csum, sh);
#if defined(__x86_64__) && defined(__AVX512F__)
                __m512 vsh = _mm512_set1_ps((float)(-sh));
                for (int j = 0; j < 64; j += 16)
                    _mm512_storeu_ps(acc + j, _mm512_add_ps(_mm512_loadu_ps(acc + j), _mm512_scalef_ps(_mm512_loadu_ps(tile_o + j), vsh)));
#else
                for (int j = 0; j < 64; j++)
                    acc[j] = acc[j] + asif_scale_pow2_down(tile_o[j], sh);
#endif
            }
        }
        float inv_den = 1.0f / denom;
#if defined(__x86_64__) && defined(__AVX512F__)
        __m512 vinv = _mm512_set1_ps(inv_den);
        for (int j = 0; j < 64; j += 16)
            _mm512_storeu_ps(oh + j, _mm512_mul_ps(_mm512_loadu_ps(acc + j), vinv));
#else
        for (int j = 0; j < 64; j++) oh[j] = acc[j] * inv_den;
#endif
    }
}

static inline void asif_mha_pow2_causal(const float *restrict q,
                                        const float *restrict K,
                                        const float *restrict V,
                                        float *restrict out,
                                        size_t n_heads,
                                        size_t max_t,
                                        size_t cur_len) {
    asif_mha_pow2_causal_gqa(q, K, V, out, n_heads, n_heads, max_t, cur_len);
}

static inline void asif_swiglu_f32(const float *restrict gate,
                                   const float *restrict up,
                                   float *restrict out,
                                   size_t n) {
    size_t i = 0;
#if defined(__x86_64__) && defined(__AVX512F__)
    const __m512i vsign = _mm512_set1_epi32((int)0x80000000u);
    const __m512 vlog2e = _mm512_set1_ps(asif_u32_to_f32(0x3fb8aa3bu));
    const __m512 vhalf  = _mm512_set1_ps(0.5f);
    const __m512 vone   = _mm512_set1_ps(1.0f);
    const __m512 vzero  = _mm512_setzero_ps();
    const __m512 vhi    = _mm512_set1_ps(88.0f);
    const __m512 vlo    = _mm512_set1_ps(-25.0f);
    const __m512 c7 = _mm512_set1_ps(asif_u32_to_f32(0x377febc9u));
    const __m512 c6 = _mm512_set1_ps(asif_u32_to_f32(0x39218499u));
    const __m512 c5 = _mm512_set1_ps(asif_u32_to_f32(0x3aaec3ffu));
    const __m512 c4 = _mm512_set1_ps(asif_u32_to_f32(0x3c1d955bu));
    const __m512 c3 = _mm512_set1_ps(asif_u32_to_f32(0x3d635847u));
    const __m512 c2 = _mm512_set1_ps(asif_u32_to_f32(0x3e75fdf0u));
    const __m512 c1 = _mm512_set1_ps(asif_u32_to_f32(0x3f317218u));
    for (; i + 16 <= n; i += 16) {
        __m512 g   = _mm512_loadu_ps(gate + i);
        __m512 u   = _mm512_loadu_ps(up + i);
        __m512 ng  = _mm512_castsi512_ps(_mm512_xor_epi32(_mm512_castps_si512(g), vsign));
        __m512 y   = _mm512_mul_ps(ng, vlog2e);
        __m512 nf  = _mm512_roundscale_ps(_mm512_add_ps(y, vhalf), _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC);
        __m512 f   = _mm512_sub_ps(y, nf);
        __m512 f2  = _mm512_mul_ps(f, f);
        __m512 p23 = _mm512_fmadd_ps(c3, f, c2);
        __m512 p45 = _mm512_fmadd_ps(c5, f, c4);
        __m512 p67 = _mm512_fmadd_ps(c7, f, c6);
        __m512 p47 = _mm512_fmadd_ps(p67, f2, p45);
        __m512 p27 = _mm512_fmadd_ps(p47, f2, p23);
        __m512 p   = _mm512_fmadd_ps(_mm512_fmadd_ps(p27, f, c1), f, vone);
        __m512 e   = _mm512_scalef_ps(p, nf);
        __m512 sig = _mm512_div_ps(vone, _mm512_add_ps(vone, e));
        sig = _mm512_mask_blend_ps(_mm512_cmp_ps_mask(y, vhi, _CMP_GE_OQ), sig, vzero);
        sig = _mm512_mask_blend_ps(_mm512_cmp_ps_mask(y, vlo, _CMP_LE_OQ), sig, vone);
        _mm512_storeu_ps(out + i, _mm512_mul_ps(_mm512_mul_ps(g, sig), u));
    }
#endif
    for (; i < n; i++) {
        float sig = asif_sigmoid_poly_f32(gate[i]);
        out[i] = (gate[i] * sig) * up[i];
    }
}

static inline void asif_vec_add_f32(const float *restrict a,
                                    const float *restrict b,
                                    float *restrict out,
                                    size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = a[i] + b[i];
}

static inline uint32_t asif_greedy_argmax(const float *restrict logits, size_t vocab) {
    uint32_t best = 0;
    float best_v = logits[0];
    for (size_t i = 1; i < vocab; i++) {
        if (logits[i] > best_v) { best_v = logits[i]; best = (uint32_t)i; }
    }
    return best;
}

typedef struct {
    size_t D;       /* 512 (16 blocks of 32) */
    size_t n_heads; /* 8 (d_head = 64) */
    size_t t_kv;    /* 256 (16 tiles of 16) */
    size_t D_ff;    /* 1024 (32 blocks of 32) */
    size_t vocab;   /* 256 */
    float eps;      /* 1e-5f */
    const float *norm1_w;       /* [D] */
    const float *norm2_w;       /* [D] */
    const AsIfQ4Block *W_q;     /* [D, D/32] */
    const AsIfQ4Block *W_o;     /* [D, D/32] */
    const AsIfQ4Block *W_gate;  /* [D_ff, D/32] */
    const AsIfQ4Block *W_up;    /* [D_ff, D/32] */
    const AsIfQ4Block *W_down;  /* [D, D_ff/32] */
    const AsIfQ4Block *W_lm;    /* [vocab, D/32] */
    const float *K_cache;       /* [n_heads, t_kv, 64] */
    const float *V_cache;       /* [n_heads, t_kv, 64] */
} AsIfLlamaLayer;

/* Complete Bit-Exact Llama-3 Transformer Layer + LM Head (single token). */
static inline uint32_t asif_llama_layer_token(const AsIfLlamaLayer *L,
                                              const float *restrict h_in,
                                              float *restrict h_out,
                                              float *restrict logits_out) {
    float x1[512], q[512], attn[512], o[512], h_mid[512], x2[512];
    float gate[1024], up[1024], ffn[1024], down[512];
    AsIfQ8Block qd[16], qff[32];

    as_if_rmsnorm32_row(x1, h_in, L->norm1_w, L->D, L->eps);
    asif_e8m0_quantize_q8(x1, qd, L->D / 32);
    as_if_q4_q8_gemv_fast(L->W_q, qd, q, L->D, L->D / 32);
    asif_mha_pow2_online(q, L->K_cache, L->V_cache, attn, L->n_heads, L->t_kv);
    asif_e8m0_quantize_q8(attn, qd, L->D / 32);
    as_if_q4_q8_gemv_fast(L->W_o, qd, o, L->D, L->D / 32);
    asif_vec_add_f32(h_in, o, h_mid, L->D);

    as_if_rmsnorm32_row(x2, h_mid, L->norm2_w, L->D, L->eps);
    asif_e8m0_quantize_q8(x2, qd, L->D / 32);
    as_if_q4_q8_gemv_fast(L->W_gate, qd, gate, L->D_ff, L->D / 32);
    as_if_q4_q8_gemv_fast(L->W_up,   qd, up,   L->D_ff, L->D / 32);
    asif_swiglu_f32(gate, up, ffn, L->D_ff);
    asif_e8m0_quantize_q8(ffn, qff, L->D_ff / 32);
    as_if_q4_q8_gemv_fast(L->W_down, qff, down, L->D, L->D_ff / 32);
    asif_vec_add_f32(h_mid, down, h_out, L->D);

    asif_e8m0_quantize_q8(h_out, qd, L->D / 32);
    as_if_q4_q8_gemv_fast(L->W_lm, qd, logits_out, L->vocab, L->D / 32);
    return asif_greedy_argmax(logits_out, L->vocab);
}

#endif
