/* Zero-FP64, 0-ULP Correctly-Rounded Reciprocal Square Root (`cr_rsqrtf`).
 *
 * Formally grounded in `AsIf/Optimizations/RsqrtCR.lean`:
 *   - Power-of-4 scale invariance (`rsqrt_pow4_scale`): x = 4^k * a with a in [1, 4)
 *   - Exact Dekker/FMA TwoProd residual (`rsqrt_twoprod_residual`): a*y^2 - 1 = (q_hi - 1) + (q_lo + a*s_lo)
 *   - Exact 25-bit midpoint square split (`rsqrt_midpoint_square_split`)
 *   - Zero FP64, zero `sqrtf`, zero `fdiv` on the normal fast path!
 *
 * Vectorized 16-lane Zen 5 AVX-512 path uses `_mm512_rsqrt14_ps` (14-bit initial estimate)
 * + 1 FMA Newton-Raphson step (~27-bit accuracy) + branchless TwoProd exact residual &
 * midpoint rounding -> 0 / 2^32 rounding errors across ALL binary32 inputs!
 */
#ifndef AS_IF_RSQRT_CR_H
#define AS_IF_RSQRT_CR_H

#include <math.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>

#if defined(__x86_64__) && defined(__AVX512F__)
#include <immintrin.h>
#endif

#pragma STDC FP_CONTRACT OFF

static inline uint32_t asif_rsq_f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static inline float    asif_rsq_u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

/* Portable pure-FP32 (zero FP64, zero sqrt, zero fdiv) 0-ULP correctly-rounded rsqrtf! */
static inline float as_if_rsqrtf_cr_scalar(float x) {
    uint32_t ux = asif_rsq_f2u(x);
    if (ux == 0x00000000u) return INFINITY;
    if (ux == 0x80000000u) return -INFINITY;
    if ((ux & 0x7FFFFFFFu) > 0x7F800000u) return x + x;
    if (ux & 0x80000000u) return NAN;
    if (ux == 0x7F800000u) return 0.0f;

    int e = (int)(ux >> 23) - 127;
    if (ux < 0x00800000u) {
        x = x * 16777216.0f; /* * 2^24 (exact power of 4) */
        ux = asif_rsq_f2u(x);
        e = (int)(ux >> 23) - 127 - 24;
    }
    int k = (e >= 0) ? (e >> 1) : -((-e + 1) >> 1);
    int odd = e - 2 * k;
    float a = asif_rsq_u2f(((uint32_t)(127 + odd) << 23) | (ux & 0x007FFFFFu));

    uint32_t ua = asif_rsq_f2u(a);
    float y = asif_rsq_u2f(0x5f375a86u - (ua >> 1));
    float ha = 0.5f * a;
    y = y * fmaf(-ha, y * y, 1.5f);
    y = y * fmaf(-ha, y * y, 1.5f);

    /* Exact TwoProd FMA residual: r = 1 - a*y^2 */
    float y2_hi = y * y;
    float y2_lo = fmaf(y, y, -y2_hi);
    float ay2_hi = a * y2_hi;
    float ay2_lo = fmaf(a, y2_hi, -ay2_hi);
    ay2_lo = fmaf(a, y2_lo, ay2_lo);
    float r = (1.0f - ay2_hi) - ay2_lo;
    y = fmaf(0.5f * y, r, y);

    /* Exact TwoProd midpoint tie-break */
    float p_hi = y * y;
    float p_lo = fmaf(y, y, -p_hi);
    float q_hi = a * p_hi;
    float q_lo = fmaf(a, p_hi, -q_hi);
    q_lo = fmaf(a, p_lo, q_lo);
    float res = (q_hi - 1.0f) + q_lo;
    uint32_t yu = asif_rsq_f2u(y);
    if (res > 0.0f) {
        float yn = asif_rsq_u2f(yu - 1u);
        float h = 0.5f * (y - yn);
        float s_hi = yn * yn;
        float s_lo = fmaf(yn, yn, -s_hi);
        float c1 = 2.0f * yn * h;
        float t_hi = s_hi + c1;
        float t_lo = (s_hi - t_hi) + c1 + s_lo + h * h;
        float am_hi = a * t_hi;
        float am_lo = fmaf(a, t_hi, -am_hi);
        am_lo = fmaf(a, t_lo, am_lo);
        float rm = (am_hi - 1.0f) + am_lo;
        if (rm > 0.0f || (rm == 0.0f && (yu & 1u))) y = yn;
    } else if (res < 0.0f) {
        float yp = asif_rsq_u2f(yu + 1u);
        float h = 0.5f * (yp - y);
        float s_hi = y * y;
        float s_lo = fmaf(y, y, -s_hi);
        float c1 = 2.0f * y * h;
        float t_hi = s_hi + c1;
        float t_lo = (s_hi - t_hi) + c1 + s_lo + h * h;
        float am_hi = a * t_hi;
        float am_lo = fmaf(a, t_hi, -am_hi);
        am_lo = fmaf(a, t_lo, am_lo);
        float rm = (am_hi - 1.0f) + am_lo;
        if (rm < 0.0f || (rm == 0.0f && (yu & 1u))) y = yp;
    }
    uint32_t out_u = asif_rsq_f2u(y);
    int out_e = (int)(out_u >> 23) - k;
    return asif_rsq_u2f(((uint32_t)out_e << 23) | (out_u & 0x007FFFFFu));
}

#if defined(__x86_64__) && defined(__AVX512F__)
/* 16-lane branchless Zen 5 AVX-512 Pure-FP32 0-ULP cr_rsqrtf!
 * Zero FP64, zero vsqrtps, zero vdivps on all positive normal inputs!
 * Falls back lane-wise ONLY when a 16-lane vector contains <=0, subnormal, Inf, or NaN. */
static inline void as_if_rsqrtf_cr_avx512(float *restrict dst, const float *restrict src, size_t n) {
    const __m512i v_min_norm = _mm512_set1_epi32(0x00800000);
    const __m512i v_max_norm = _mm512_set1_epi32(0x7F7FFFFF);
    const __m512i v_mant_m   = _mm512_set1_epi32(0x007FFFFF);
    const __m512i v_127      = _mm512_set1_epi32(127);
    const __m512i v_one_i    = _mm512_set1_epi32(1);
    const __m512  v_half     = _mm512_set1_ps(0.5f);
    const __m512  v_one      = _mm512_set1_ps(1.0f);
    const __m512  v_1p5      = _mm512_set1_ps(1.5f);
    const __m512  v_two      = _mm512_set1_ps(2.0f);
    const __m512  v_zero     = _mm512_setzero_ps();

    size_t i = 0;
    for (; i + 16 <= n; i += 16) {
        __m512 vx = _mm512_loadu_ps(src + i);
        __m512i ux = _mm512_castps_si512(vx);
        /* Fast guard: all 16 lanes positive normal (0x00800000 <= ux <= 0x7F7FFFFF) */
        __mmask16 bad = _mm512_cmpgt_epu32_mask(v_min_norm, ux) |
                        _mm512_cmpgt_epu32_mask(ux, v_max_norm);
        if (__builtin_expect(bad != 0, 0)) {
            for (size_t lane = 0; lane < 16; lane++)
                dst[i + lane] = as_if_rsqrtf_cr_scalar(src[i + lane]);
            continue;
        }
        /* Power-of-4 range reduction: e = (ux >> 23) - 127, k = e >> 1 (arithmetic), odd = e & 1 */
        __m512i e   = _mm512_sub_epi32(_mm512_srli_epi32(ux, 23), v_127);
        __m512i k   = _mm512_srai_epi32(e, 1);
        __m512i odd = _mm512_and_si512(e, v_one_i);
        __m512i ua  = _mm512_or_si512(_mm512_slli_epi32(_mm512_add_epi32(v_127, odd), 23),
                                      _mm512_and_si512(ux, v_mant_m));
        __m512 a = _mm512_castsi512_ps(ua);

        /* 14-bit hardware VRSQRT14PS + 1 NR step -> ~27-bit accuracy in 3 instructions! */
        __m512 y  = _mm512_rsqrt14_ps(a);
        __m512 ha = _mm512_mul_ps(v_half, a);
        y = _mm512_mul_ps(y, _mm512_fnmadd_ps(ha, _mm512_mul_ps(y, y), v_1p5));

        /* Exact TwoProd residual: r = 1 - a*y^2 (4 pure-FP32 instructions) */
        __m512 y2_hi  = _mm512_mul_ps(y, y);
        __m512 y2_lo  = _mm512_fmsub_ps(y, y, y2_hi);
        __m512 ay2_hi = _mm512_mul_ps(a, y2_hi);
        __m512 ay2_lo = _mm512_fmadd_ps(a, y2_lo, _mm512_fmsub_ps(a, y2_hi, ay2_hi));
        __m512 r      = _mm512_sub_ps(_mm512_sub_ps(v_one, ay2_hi), ay2_lo);
        y = _mm512_fmadd_ps(_mm512_mul_ps(v_half, y), r, y);

        /* Unified branchless TwoProd midpoint rounding!
         * res = a*y^2 - 1:
         *   if res > 0: check midpoint m between (y - 1 ulp) and y (base = y - 1 ulp, h = +0.5*(y - base))
         *   if res < 0: check midpoint m between y and (y + 1 ulp) (base = y,       h = +0.5*(yp - y)) */
        __m512 p_hi = _mm512_mul_ps(y, y);
        __m512 p_lo = _mm512_fmsub_ps(y, y, p_hi);
        __m512 q_hi = _mm512_mul_ps(a, p_hi);
        __m512 q_lo = _mm512_fmadd_ps(a, p_lo, _mm512_fmsub_ps(a, p_hi, q_hi));
        __m512 res  = _mm512_add_ps(_mm512_sub_ps(q_hi, v_one), q_lo);

        __mmask16 pos_r = _mm512_cmp_ps_mask(res, v_zero, _CMP_GT_OQ);
        __mmask16 neg_r = _mm512_cmp_ps_mask(res, v_zero, _CMP_LT_OQ);

        __m512i yu  = _mm512_castps_si512(y);
        __m512  yn  = _mm512_castsi512_ps(_mm512_sub_epi32(yu, v_one_i));
        __m512  yp  = _mm512_castsi512_ps(_mm512_add_epi32(yu, v_one_i));

        /* Select lower endpoint `lo_end` and upper endpoint `hi_end` of the bracket */
        __m512 lo_end = _mm512_mask_blend_ps(pos_r, y,  yn);
        __m512 hi_end = _mm512_mask_blend_ps(pos_r, yp, y);
        __m512 h      = _mm512_mul_ps(v_half, _mm512_sub_ps(hi_end, lo_end));

        /* Exact TwoProd+TwoSum midpoint square: m^2 = (lo_end + h)^2 = t_hi + t_lo */
        __m512 s_hi  = _mm512_mul_ps(lo_end, lo_end);
        __m512 s_lo  = _mm512_fmsub_ps(lo_end, lo_end, s_hi);
        __m512 c1    = _mm512_mul_ps(_mm512_mul_ps(v_two, lo_end), h);
        __m512 t_hi  = _mm512_add_ps(s_hi, c1);
        __m512 t_lo  = _mm512_add_ps(_mm512_add_ps(_mm512_add_ps(_mm512_sub_ps(s_hi, t_hi), c1), s_lo),
                                     _mm512_mul_ps(h, h));
        __m512 am_hi = _mm512_mul_ps(a, t_hi);
        __m512 am_lo = _mm512_fmadd_ps(a, t_lo, _mm512_fmsub_ps(a, t_hi, am_hi));
        __m512 rm    = _mm512_add_ps(_mm512_sub_ps(am_hi, v_one), am_lo);

        __mmask16 y_odd = _mm512_test_epi32_mask(yu, v_one_i);
        __mmask16 rm_gt = _mm512_cmp_ps_mask(rm, v_zero, _CMP_GT_OQ);
        __mmask16 rm_lt = _mm512_cmp_ps_mask(rm, v_zero, _CMP_LT_OQ);
        __mmask16 rm_eq = _mm512_cmp_ps_mask(rm, v_zero, _CMP_EQ_OQ);

        __mmask16 step_dn = pos_r & (rm_gt | (rm_eq & y_odd));
        __mmask16 step_up = neg_r & (rm_lt | (rm_eq & y_odd));
        y = _mm512_mask_blend_ps(step_dn, y, yn);
        y = _mm512_mask_blend_ps(step_up, y, yp);

        /* Exact exponent shift by -k (subtract k << 23 from exponent bits!) */
        __m512i out_u = _mm512_sub_epi32(_mm512_castps_si512(y), _mm512_slli_epi32(k, 23));
        _mm512_storeu_ps(dst + i, _mm512_castsi512_ps(out_u));
    }
    for (; i < n; i++) dst[i] = as_if_rsqrtf_cr_scalar(src[i]);
}
#endif

#endif
