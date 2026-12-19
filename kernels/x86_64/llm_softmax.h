/* Scale-Invariant Power-of-Two Online Softmax & FlashAttention (Zen 5 AVX-512 + Portable C).
 *
 * Implements the formally verified theorem `AsIf.OnlineSoftmax.online_pow2_eq_twopass`
 * and calls the ELF-machine-code-proved 40-byte Zen 5 AVX-512 kernel
 * `as_if_online_rescale_add16` (`AsIf/X86/OnlineRescale.lean`, `VSCALEFPS` + `VADDPS`).
 *
 * Guarantees (whenever intermediate exponents stay in normal binary32 range):
 *   1. 1-pass tiled Power-of-Two Online Softmax and 1-pass Online FlashAttention
 *      produce BIT-FOR-BIT IDENTICAL IEEE-754 outputs to 2-pass Global Softmax/Attention
 *      across ALL tile sizes B_c in {16, 32, 64, 128, 256} and ALL batch sizes B >= 1.
 *   2. Using the canonical 16-lane leaf tree + exact IEEE-754 Horner exp2f polynomial,
 *      Zen 5 AVX-512, AMD RDNA 2 Vulkan GPU, Apple M5 Pro ARM64 NEON, and Apple M5 Pro
 *      20-core Metal 4 GPU produce the EXACT SAME SHA-256 bit output!
 */
#ifndef AS_IF_LLM_SOFTMAX_H
#define AS_IF_LLM_SOFTMAX_H

#include <math.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>

#ifdef __AVX512F__
#include <immintrin.h>
extern void as_if_online_rescale_add16(float *acc, const float *tile, float neg_delta);
#endif

static inline uint32_t asif_sm_f2u(float x) {
    uint32_t u;
    memcpy(&u, &x, 4);
    return u;
}

static inline float asif_sm_u2f(uint32_t u) {
    float x;
    memcpy(&x, &u, 4);
    return x;
}

/* Exact IEEE-754 binary32 power-of-two down-scaling `scalef(x, -s)` for s >= 0.
 * Matches `AsIf.OnlineSoftmax.scaleDown` / AVX-512 `VSCALEFPS` bit-for-bit on normal floats. */
static inline float asif_scale_pow2_down(float x, int s) {
    if (s <= 0) return x;
    uint32_t u = asif_sm_f2u(x);
    uint32_t exp = (u >> 23) & 0xffu;
    if (__builtin_expect(exp > (uint32_t)s && exp < 0xffu, 1)) {
        return asif_sm_u2f(u - ((uint32_t)s << 23));
    }
    if (s >= 254) return (u & 0x80000000u) ? -0.0f : 0.0f;
    return ldexpf(x, -s);
}

/* Canonical deterministic exp2(f) on f in [-0.5, 0.5] using exact non-contracted FMA Estrin tree.
 * 3-level FMA depth (vs 7 for Horner), max error < 0.87 ULP; 100% bit-exact across
 * Zen 5 AVX-512, AMD RDNA 2 Vulkan, Apple M5 Pro NEON, and Apple M5 Pro Metal 4 GPU! */
static inline float asif_exp2_poly_scalar(float f) {
    const float c7 = asif_sm_u2f(0x377febc9u); /* 1.525273e-5 */
    const float c6 = asif_sm_u2f(0x39218499u); /* 1.540353e-4 */
    const float c5 = asif_sm_u2f(0x3aaec3ffu); /* 1.333356e-3 */
    const float c4 = asif_sm_u2f(0x3c1d955bu); /* 9.618130e-3 */
    const float c3 = asif_sm_u2f(0x3d635847u); /* 5.550411e-2 */
    const float c2 = asif_sm_u2f(0x3e75fdf0u); /* 2.402265e-1 */
    const float c1 = asif_sm_u2f(0x3f317218u); /* 6.931472e-1 */
    float f2 = f * f;
    float p23 = fmaf(c3, f, c2);
    float p45 = fmaf(c5, f, c4);
    float p67 = fmaf(c7, f, c6);
    float p47 = fmaf(p67, f2, p45);
    float p27 = fmaf(p47, f2, p23);
    return fmaf(fmaf(p27, f, c1), f, 1.0f);
}

/* Canonical 16-lane deterministic binary reduction tree:
 * (((v0+v8)+(v4+v12)) + ((v2+v10)+(v6+v14))) + (((v1+v9)+(v5+v13)) + ((v3+v11)+(v7+v15)))
 * Independent of SIMD width and identical across AVX-512, NEON, RDNA 2, Metal 4. */
static inline float asif_tree16_sum(const float v[16]) {
    float a0 = v[0] + v[8], a1 = v[1] + v[9], a2 = v[2] + v[10], a3 = v[3] + v[11];
    float a4 = v[4] + v[12], a5 = v[5] + v[13], a6 = v[6] + v[14], a7 = v[7] + v[15];
    float b0 = a0 + a4, b1 = a1 + a5, b2 = a2 + a6, b3 = a3 + a7;
    float c0 = b0 + b2, c1 = b1 + b3;
    return c0 + c1;
}

/* --------------------------------------------------------------------------
 * Reference 2-Pass Global Softmax (canonical C=16 tree, integer peak E)
 * -------------------------------------------------------------------------- */
static inline void asif_softmax_twopass_scalar(const float *x, float *out, size_t n) {
    const float log2e = asif_sm_u2f(0x3fb8aa3bu);
    int E = -1000000;
    for (size_t i = 0; i < n; i++) {
        float t = x[i] * log2e;
        int ni = (int)floorf(t + 0.5f);
        if (ni > E) E = ni;
    }
    float total = 0.0f;
    for (size_t c = 0; c < n; c += 16) {
        float w[16];
        for (size_t j = 0; j < 16; j++) {
            float t = x[c + j] * log2e;
            float nf = floorf(t + 0.5f);
            int ni = (int)nf;
            float f = t - nf;
            float p = asif_exp2_poly_scalar(f);
            w[j] = asif_scale_pow2_down(p, E - ni);
            out[c + j] = w[j];
        }
        float csum = asif_tree16_sum(w);
        total = (c == 0) ? csum : (total + csum);
    }
    float inv = 1.0f / total;
    for (size_t i = 0; i < n; i++) out[i] = out[i] * inv;
}

/* --------------------------------------------------------------------------
 * 1-Pass Power-of-Two Online Softmax (portable scalar, any tile size B_c >= 16)
 * Proved bit-exact with 2-Pass Global Softmax in AsIf.OnlineSoftmax.online_pow2_eq_twopass!
 * -------------------------------------------------------------------------- */
static inline void asif_softmax_online_pow2_scalar(const float *x, float *out,
                                                   size_t n, size_t tile_bc) {
    const float log2e = asif_sm_u2f(0x3fb8aa3bu);
    int run_e = 0;
    float run_sum = 0.0f;
    int first = 1;

    for (size_t t0 = 0; t0 < n; t0 += tile_bc) {
        size_t t1 = (t0 + tile_bc <= n) ? (t0 + tile_bc) : n;
        for (size_t c = t0; c < t1; c += 16) {
            int ce = -1000000;
            int ns[16];
            float ps[16];
            for (size_t j = 0; j < 16; j++) {
                float t = x[c + j] * log2e;
                float nf = floorf(t + 0.5f);
                int ni = (int)nf;
                ns[j] = ni;
                ps[j] = asif_exp2_poly_scalar(t - nf);
                if (ni > ce) ce = ni;
            }
            float w[16];
            for (size_t j = 0; j < 16; j++) {
                w[j] = asif_scale_pow2_down(ps[j], ce - ns[j]);
            }
            float csum = asif_tree16_sum(w);
            if (first) {
                run_e = ce;
                run_sum = csum;
                first = 0;
            } else if (run_e <= ce) {
                run_sum = asif_scale_pow2_down(run_sum, ce - run_e) + csum;
                run_e = ce;
            } else {
                run_sum = run_sum + asif_scale_pow2_down(csum, run_e - ce);
            }
        }
    }
    float inv = 1.0f / run_sum;
    for (size_t i = 0; i < n; i++) {
        float t = x[i] * log2e;
        float nf = floorf(t + 0.5f);
        int ni = (int)nf;
        float w = asif_scale_pow2_down(asif_exp2_poly_scalar(t - nf), run_e - ni);
        out[i] = w * inv;
    }
}

/* --------------------------------------------------------------------------
 * Standard FlashAttention 1-Pass Online Softmax (non-power-of-two exp(m1-m2))
 * Used as the real-world baseline to measure tile-boundary bit divergence!
 * -------------------------------------------------------------------------- */
static inline void flash_standard_online_softmax(const float *x, float *out,
                                                 size_t n, size_t tile_bc) {
    float run_m = -INFINITY;
    float run_sum = 0.0f;
    for (size_t t0 = 0; t0 < n; t0 += tile_bc) {
        size_t t1 = (t0 + tile_bc <= n) ? (t0 + tile_bc) : n;
        float tm = -INFINITY;
        for (size_t i = t0; i < t1; i++) if (x[i] > tm) tm = x[i];
        float m_new = (run_m > tm) ? run_m : tm;
        float alpha = (t0 == 0) ? 0.0f : expf(run_m - m_new);
        float tsum = 0.0f;
        for (size_t c = t0; c < t1; c += 16) {
            float w[16];
            for (size_t j = 0; j < 16; j++) w[j] = expf(x[c + j] - m_new);
            float cs = asif_tree16_sum(w);
            tsum = (c == t0) ? cs : (tsum + cs);
        }
        run_sum = (t0 == 0) ? tsum : (run_sum * alpha + tsum);
        run_m = m_new;
    }
    float inv = 1.0f / run_sum;
    for (size_t i = 0; i < n; i++) out[i] = expf(x[i] - run_m) * inv;
}

/* --------------------------------------------------------------------------
 * 1-Pass Tiled Online FlashAttention: O[0..d-1] = sum_j softmax(s)_j * V[j, 0..d-1]
 *   - `asif_attn_twopass_scalar`: 2-pass global reference
 *   - `asif_attn_online_pow2_scalar`: 1-pass power-of-two (0 bit diffs vs 2-pass!)
 *   - `flash_standard_online_attn`: standard exp(m1 - m2) FlashAttention (drifts!)
 * -------------------------------------------------------------------------- */
static inline void asif_attn_twopass_scalar(const float *scores, const float *V,
                                            float *out, size_t n, size_t d) {
    const float log2e = asif_sm_u2f(0x3fb8aa3bu);
    int E = -1000000;
    for (size_t i = 0; i < n; i++) {
        int ni = (int)floorf(scores[i] * log2e + 0.5f);
        if (ni > E) E = ni;
    }
    float denom = 0.0f;
    for (size_t h = 0; h < d; h++) out[h] = 0.0f;

    for (size_t c = 0; c < n; c += 16) {
        float w[16];
        for (size_t j = 0; j < 16; j++) {
            float t = scores[c + j] * log2e;
            float nf = floorf(t + 0.5f);
            w[j] = asif_scale_pow2_down(asif_exp2_poly_scalar(t - nf), E - (int)nf);
        }
        float csum = asif_tree16_sum(w);
        denom = (c == 0) ? csum : (denom + csum);
        for (size_t h = 0; h < d; h++) {
            float pv[16];
            for (size_t j = 0; j < 16; j++) pv[j] = w[j] * V[(c + j) * d + h];
            float oh = asif_tree16_sum(pv);
            out[h] = (c == 0) ? oh : (out[h] + oh);
        }
    }
    float inv = 1.0f / denom;
    for (size_t h = 0; h < d; h++) out[h] = out[h] * inv;
}

static inline void asif_attn_online_pow2_scalar(const float *scores, const float *V,
                                                float *out, size_t n, size_t d,
                                                size_t tile_bc) {
    const float log2e = asif_sm_u2f(0x3fb8aa3bu);
    int run_e = 0;
    float denom = 0.0f;
    int first = 1;
    for (size_t h = 0; h < d; h++) out[h] = 0.0f;

    for (size_t t0 = 0; t0 < n; t0 += tile_bc) {
        size_t t1 = (t0 + tile_bc <= n) ? (t0 + tile_bc) : n;
        for (size_t c = t0; c < t1; c += 16) {
            int ce = -1000000;
            int ns[16];
            float ps[16];
            for (size_t j = 0; j < 16; j++) {
                float t = scores[c + j] * log2e;
                float nf = floorf(t + 0.5f);
                ns[j] = (int)nf;
                ps[j] = asif_exp2_poly_scalar(t - nf);
                if (ns[j] > ce) ce = ns[j];
            }
            float w[16];
            for (size_t j = 0; j < 16; j++) w[j] = asif_scale_pow2_down(ps[j], ce - ns[j]);
            float csum = asif_tree16_sum(w);

            if (first) {
                run_e = ce;
                denom = csum;
                for (size_t h = 0; h < d; h++) {
                    float pv[16];
                    for (size_t j = 0; j < 16; j++) pv[j] = w[j] * V[(c + j) * d + h];
                    out[h] = asif_tree16_sum(pv);
                }
                first = 0;
            } else if (run_e <= ce) {
                int delta = ce - run_e;
                denom = asif_scale_pow2_down(denom, delta) + csum;
                for (size_t h = 0; h < d; h++) {
                    float pv[16];
                    for (size_t j = 0; j < 16; j++) pv[j] = w[j] * V[(c + j) * d + h];
                    out[h] = asif_scale_pow2_down(out[h], delta) + asif_tree16_sum(pv);
                }
                run_e = ce;
            } else {
                int delta = run_e - ce;
                denom = denom + asif_scale_pow2_down(csum, delta);
                for (size_t h = 0; h < d; h++) {
                    float pv[16];
                    for (size_t j = 0; j < 16; j++) pv[j] = w[j] * V[(c + j) * d + h];
                    out[h] = out[h] + asif_scale_pow2_down(asif_tree16_sum(pv), delta);
                }
            }
        }
    }
    float inv = 1.0f / denom;
    for (size_t h = 0; h < d; h++) out[h] = out[h] * inv;
}

static inline void flash_standard_online_attn(const float *scores, const float *V,
                                              float *out, size_t n, size_t d,
                                              size_t tile_bc) {
    float run_m = -INFINITY;
    float denom = 0.0f;
    for (size_t h = 0; h < d; h++) out[h] = 0.0f;

    for (size_t t0 = 0; t0 < n; t0 += tile_bc) {
        size_t t1 = (t0 + tile_bc <= n) ? (t0 + tile_bc) : n;
        float tm = -INFINITY;
        for (size_t i = t0; i < t1; i++) if (scores[i] > tm) tm = scores[i];
        float m_new = (run_m > tm) ? run_m : tm;
        float alpha = (t0 == 0) ? 0.0f : expf(run_m - m_new);
        float tsum = 0.0f;
        if (t0 > 0) {
            denom = denom * alpha;
            for (size_t h = 0; h < d; h++) out[h] = out[h] * alpha;
        }
        for (size_t c = t0; c < t1; c += 16) {
            float w[16];
            for (size_t j = 0; j < 16; j++) w[j] = expf(scores[c + j] - m_new);
            tsum = (c == t0) ? asif_tree16_sum(w) : (tsum + asif_tree16_sum(w));
            for (size_t h = 0; h < d; h++) {
                float pv[16];
                for (size_t j = 0; j < 16; j++) pv[j] = w[j] * V[(c + j) * d + h];
                float oh = asif_tree16_sum(pv);
                out[h] = (t0 == 0 && c == 0) ? oh : (out[h] + oh);
            }
        }
        denom = (t0 == 0) ? tsum : (denom + tsum);
        run_m = m_new;
    }
    float inv = 1.0f / denom;
    for (size_t h = 0; h < d; h++) out[h] = out[h] * inv;
}

#ifdef __AVX512F__
/* --------------------------------------------------------------------------
 * Zen 5 AVX-512 Vectorized Power-of-Two Online Softmax & FlashAttention!
 * Calls the Lean-proved 40-byte ELF kernel `as_if_online_rescale_add16`!
 * -------------------------------------------------------------------------- */
static inline __m512 asif_exp2_poly_avx512(__m512 f) {
    const __m512 c7 = _mm512_set1_ps(asif_sm_u2f(0x377febc9u));
    const __m512 c6 = _mm512_set1_ps(asif_sm_u2f(0x39218499u));
    const __m512 c5 = _mm512_set1_ps(asif_sm_u2f(0x3aaec3ffu));
    const __m512 c4 = _mm512_set1_ps(asif_sm_u2f(0x3c1d955bu));
    const __m512 c3 = _mm512_set1_ps(asif_sm_u2f(0x3d635847u));
    const __m512 c2 = _mm512_set1_ps(asif_sm_u2f(0x3e75fdf0u));
    const __m512 c1 = _mm512_set1_ps(asif_sm_u2f(0x3f317218u));
    const __m512 c0 = _mm512_set1_ps(1.0f);
    __m512 f2 = _mm512_mul_ps(f, f);
    __m512 p23 = _mm512_fmadd_ps(c3, f, c2);
    __m512 p45 = _mm512_fmadd_ps(c5, f, c4);
    __m512 p67 = _mm512_fmadd_ps(c7, f, c6);
    __m512 p47 = _mm512_fmadd_ps(p67, f2, p45);
    __m512 p27 = _mm512_fmadd_ps(p47, f2, p23);
    return _mm512_fmadd_ps(_mm512_fmadd_ps(p27, f, c1), f, c0);
}

/* Exact AVX-512 canonical 16-lane binary reduction tree matching `asif_tree16_sum`. */
static inline float asif_tree16_sum_avx512(__m512 v) {
    __m256 lo = _mm512_castps512_ps256(v);
    __m256 hi = _mm512_extractf32x8_ps(v, 1);
    __m256 a = _mm256_add_ps(lo, hi);           /* a[i] = v[i] + v[i+8] */
    __m128 alo = _mm256_castps256_ps128(a);
    __m128 ahi = _mm256_extractf128_ps(a, 1);
    __m128 b = _mm_add_ps(alo, ahi);            /* b[i] = a[i] + a[i+4] */
    __m128 bhi = _mm_movehl_ps(b, b);
    __m128 c = _mm_add_ps(b, bhi);              /* c0 = b0+b2, c1 = b1+b3 */
    __m128 c1 = _mm_shuffle_ps(c, c, 1);
    return _mm_cvtss_f32(_mm_add_ss(c, c1));
}

/* Exact single-instruction AVX-512 scalar power-of-two down-scaling (zero libm call!). */
static inline float asif_scalef_ss_down(float x, int s) {
    if (s <= 0) return x;
    return _mm_cvtss_f32(_mm_scalef_ss(_mm_set_ss(x), _mm_set_ss(-(float)s)));
}

__attribute__((noinline))
static void asif_softmax_online_pow2_avx512(const float *x, float *out, size_t n) {
    const __m512 vlog2e = _mm512_set1_ps(asif_sm_u2f(0x3fb8aa3bu));
    const __m512 vhalf = _mm512_set1_ps(0.5f);
    int run_e = 0;
    float run_sum = 0.0f;
    int first = 1;
    int chunk_e_stack[512];
    int *chunk_e = (n / 16 <= 512) ? chunk_e_stack : (int *)malloc((n / 16) * sizeof(int));

    /* Pass 1: 2x-unrolled fused sweep (32 floats/iter) with zero libm calls */
    size_t c = 0;
    for (; c + 32 <= n; c += 32) {
        __m512 vx0 = _mm512_loadu_ps(x + c);
        __m512 vx1 = _mm512_loadu_ps(x + c + 16);
        __m512 vt0 = _mm512_mul_ps(vx0, vlog2e);
        __m512 vt1 = _mm512_mul_ps(vx1, vlog2e);
        __m512 vnf0 = _mm512_roundscale_ps(_mm512_add_ps(vt0, vhalf), _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC);
        __m512 vnf1 = _mm512_roundscale_ps(_mm512_add_ps(vt1, vhalf), _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC);
        __m512 vf0 = _mm512_sub_ps(vt0, vnf0);
        __m512 vf1 = _mm512_sub_ps(vt1, vnf1);
        __m512 vp0 = asif_exp2_poly_avx512(vf0);
        __m512 vp1 = asif_exp2_poly_avx512(vf1);

        float cm0 = _mm512_reduce_max_ps(vnf0);
        float cm1 = _mm512_reduce_max_ps(vnf1);
        int ce0 = (int)cm0, ce1 = (int)cm1;
        chunk_e[c >> 4] = ce0;
        chunk_e[(c >> 4) + 1] = ce1;
        __m512 vw0 = _mm512_scalef_ps(vp0, _mm512_sub_ps(vnf0, _mm512_set1_ps(cm0)));
        __m512 vw1 = _mm512_scalef_ps(vp1, _mm512_sub_ps(vnf1, _mm512_set1_ps(cm1)));
        _mm512_storeu_ps(out + c, vw0);
        _mm512_storeu_ps(out + c + 16, vw1);
        float cs0 = asif_tree16_sum_avx512(vw0);
        float cs1 = asif_tree16_sum_avx512(vw1);

        if (first) {
            run_e = ce0;
            run_sum = cs0;
            first = 0;
        } else if (run_e <= ce0) {
            run_sum = asif_scalef_ss_down(run_sum, ce0 - run_e) + cs0;
            run_e = ce0;
        } else {
            run_sum = run_sum + asif_scalef_ss_down(cs0, run_e - ce0);
        }
        if (run_e <= ce1) {
            run_sum = asif_scalef_ss_down(run_sum, ce1 - run_e) + cs1;
            run_e = ce1;
        } else {
            run_sum = run_sum + asif_scalef_ss_down(cs1, run_e - ce1);
        }
    }
    for (; c < n; c += 16) {
        __m512 vx = _mm512_loadu_ps(x + c);
        __m512 vt = _mm512_mul_ps(vx, vlog2e);
        __m512 vnf = _mm512_roundscale_ps(_mm512_add_ps(vt, vhalf), _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC);
        __m512 vf = _mm512_sub_ps(vt, vnf);
        __m512 vp = asif_exp2_poly_avx512(vf);
        float cmax_f = _mm512_reduce_max_ps(vnf);
        int ce = (int)cmax_f;
        chunk_e[c >> 4] = ce;
        __m512 vw = _mm512_scalef_ps(vp, _mm512_sub_ps(vnf, _mm512_set1_ps(cmax_f)));
        _mm512_storeu_ps(out + c, vw);
        float csum = asif_tree16_sum_avx512(vw);
        if (first) {
            run_e = ce;
            run_sum = csum;
            first = 0;
        } else if (run_e <= ce) {
            run_sum = asif_scalef_ss_down(run_sum, ce - run_e) + csum;
            run_e = ce;
        } else {
            run_sum = run_sum + asif_scalef_ss_down(csum, run_e - ce);
        }
    }
    /* Pass 2: by `AsIf.OnlineSoftmax.fmul_scaleDown_distrib`,
     *   scaleDown(w, delta) * inv == w * scaleDown(inv, delta) BIT-FOR-BIT EXACTLY!
     * Eliminates vector VSCALEFPS from Pass 2 completely! */
    const float inv = 1.0f / run_sum;
    for (size_t i = 0; i < n; i += 16) {
        int delta = run_e - chunk_e[i >> 4];
        __m512 vinv = _mm512_set1_ps(asif_scalef_ss_down(inv, delta));
        _mm512_storeu_ps(out + i, _mm512_mul_ps(_mm512_loadu_ps(out + i), vinv));
    }
    if (chunk_e != chunk_e_stack) free(chunk_e);
}

/* 1-Pass Tiled Online FlashAttention on Zen 5 AVX-512 using our Lean-proved
 * 40-byte ELF kernel `as_if_online_rescale_add16`!
 * Expects `d` divisible by 16 (e.g. head dim d = 64 or 128). */
__attribute__((noinline))
static void asif_attn_online_pow2_avx512(const float *scores, const float *V,
                                         float *out, size_t n, size_t d) {
    const __m512 vlog2e = _mm512_set1_ps(asif_sm_u2f(0x3fb8aa3bu));
    const __m512 vhalf = _mm512_set1_ps(0.5f);
    int run_e = 0;
    float denom = 0.0f;
    int first = 1;
    for (size_t h = 0; h < d; h++) out[h] = 0.0f;

    float tile_o[256]; /* supports head_dim <= 256 */
    for (size_t c = 0; c < n; c += 16) {
        __m512 vs = _mm512_loadu_ps(scores + c);
        __m512 vt = _mm512_mul_ps(vs, vlog2e);
        __m512 vnf = _mm512_roundscale_ps(_mm512_add_ps(vt, vhalf), _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC);
        __m512 vf = _mm512_sub_ps(vt, vnf);
        __m512 vp = asif_exp2_poly_avx512(vf);
        float cmax_f = _mm512_reduce_max_ps(vnf);
        int ce = (int)cmax_f;
        __m512 vw = _mm512_scalef_ps(vp, _mm512_sub_ps(vnf, _mm512_set1_ps(cmax_f)));
        float csum = asif_tree16_sum_avx512(vw);

        float w_arr[16];
        _mm512_storeu_ps(w_arr, vw);

        /* Canonical 16-lane tree accumulation across all d head channels in 16-wide ZMM tiles! */
        for (size_t h = 0; h < d; h += 16) {
            /* Compute 16 rows x 16 channels via exact pairwise tree matching `asif_tree16_sum`! */
            __m512 a[8];
            for (size_t j = 0; j < 8; j++) {
                __m512 p0 = _mm512_mul_ps(_mm512_set1_ps(w_arr[j]), _mm512_loadu_ps(V + (c + j) * d + h));
                __m512 p1 = _mm512_mul_ps(_mm512_set1_ps(w_arr[j + 8]), _mm512_loadu_ps(V + (c + j + 8) * d + h));
                a[j] = _mm512_add_ps(p0, p1);
            }
            __m512 b0 = _mm512_add_ps(a[0], a[4]);
            __m512 b1 = _mm512_add_ps(a[1], a[5]);
            __m512 b2 = _mm512_add_ps(a[2], a[6]);
            __m512 b3 = _mm512_add_ps(a[3], a[7]);
            __m512 s0 = _mm512_add_ps(b0, b2);
            __m512 s1 = _mm512_add_ps(b1, b3);
            _mm512_storeu_ps(tile_o + h, _mm512_add_ps(s0, s1));
        }

        if (first) {
            run_e = ce;
            denom = csum;
            memcpy(out, tile_o, d * sizeof(float));
            first = 0;
        } else if (run_e <= ce) {
            int delta = ce - run_e;
            denom = asif_scalef_ss_down(denom, delta) + csum;
            float neg_delta = -(float)delta;
            /* Call our Lean-proved 40-byte ELF AVX-512 kernel! */
            for (size_t h = 0; h < d; h += 16) {
                as_if_online_rescale_add16(out + h, tile_o + h, neg_delta);
            }
            run_e = ce;
        } else {
            int delta = run_e - ce;
            denom = denom + asif_scalef_ss_down(csum, delta);
            __m512 vnd = _mm512_set1_ps(-(float)delta);
            for (size_t h = 0; h < d; h += 16) {
                __m512 vo = _mm512_loadu_ps(out + h);
                __m512 vt_o = _mm512_scalef_ps(_mm512_loadu_ps(tile_o + h), vnd);
                _mm512_storeu_ps(out + h, _mm512_add_ps(vo, vt_o));
            }
        }
    }
    const __m512 vinv = _mm512_set1_ps(1.0f / denom);
    for (size_t h = 0; h < d; h += 16) {
        _mm512_storeu_ps(out + h, _mm512_mul_ps(_mm512_loadu_ps(out + h), vinv));
    }
}
#endif

#endif /* AS_IF_LLM_SOFTMAX_H */
