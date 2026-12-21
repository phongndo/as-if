#ifndef AS_IF_X86_NORM3_H
#define AS_IF_X86_NORM3_H

#include "../norm3.h"
#include <immintrin.h>

#ifndef AS_IF_NORM3_NOTE
#define AS_IF_NORM3_NOTE(label, active) ((void)0)
#endif

// The widened products are exact. Fused operations therefore implement
// the very same rounded differences used by the scalar algorithms.
static inline __mmask8 as_if_norm3_pair8(__m512d B, bool closed,
                                          __m512d x, __m512d y, __m512d z) {
    __m512d X = _mm512_mul_pd(x, x);
    __m512d t = _mm512_fmadd_pd(y, y, X);
    __m512d d = _mm512_fnmadd_pd(z, z, B);
    __mmask8 answer = _mm512_cmp_pd_mask(t, d, _CMP_LT_OQ);
    __mmask8 tie = _mm512_cmp_pd_mask(t, d, _CMP_EQ_OQ);
    AS_IF_NORM3_NOTE(unequal, (__mmask8)~tie);
    if (__builtin_expect(tie != 0, 0)) {
        __m512d Y = _mm512_mul_pd(y, y);
        __m512d hi = _mm512_max_pd(X, Y), lo = _mm512_min_pd(X, Y);
        __m512d r = _mm512_sub_pd(lo, _mm512_sub_pd(t, hi));
        __m512d c = _mm512_fnmadd_pd(z, z, _mm512_sub_pd(B, d));
        AS_IF_NORM3_NOTE(tie_lt, _mm512_mask_cmp_pd_mask(tie, r, c, _CMP_LT_OQ));
        AS_IF_NORM3_NOTE(tie_gt, _mm512_mask_cmp_pd_mask(tie, r, c, _CMP_GT_OQ));
        AS_IF_NORM3_NOTE(tie_eq, _mm512_mask_cmp_pd_mask(tie, r, c, _CMP_EQ_OQ));
        answer |= closed ? _mm512_mask_cmp_pd_mask(tie, r, c, _CMP_LE_OQ)
                         : _mm512_mask_cmp_pd_mask(tie, r, c, _CMP_LT_OQ);
    }
    return answer;
}

// The sorted version has no data-dependent fallback. 'a' must be the
// largest magnitude and 'c' the smallest. Any NaN sorts into 'a'.
static inline __mmask8 as_if_norm3_order8(__m512d B, bool closed,
                                           __m512d a, __m512d b, __m512d c) {
    __m512d d = _mm512_fnmadd_pd(b, b, _mm512_fnmadd_pd(a, a, B));
    __m512d C = _mm512_mul_pd(c, c);
    AS_IF_NORM3_NOTE(sorted, 0xffu);
    return closed ? _mm512_cmp_pd_mask(C, d, _CMP_LE_OQ)
                  : _mm512_cmp_pd_mask(C, d, _CMP_LT_OQ);
}

static inline __m512d as_if_norm3_lower(__m512 a) {
    return _mm512_cvtps_pd(_mm512_castps512_ps256(a));
}

static inline __m512d as_if_norm3_upper(__m512 a) {
    return _mm512_cvtps_pd(_mm512_extractf32x8_ps(a, 1));
}

static inline __mmask16 as_if_norm3_split16(__m512d B, bool closed,
                                            __m512 x, __m512 y, __m512 z) {
    __mmask8 lo = as_if_norm3_pair8(B, closed, as_if_norm3_lower(x),
                                   as_if_norm3_lower(y), as_if_norm3_lower(z));
    __mmask8 hi = as_if_norm3_pair8(B, closed, as_if_norm3_upper(x),
                                   as_if_norm3_upper(y), as_if_norm3_upper(z));
    return (__mmask16)((hi << 8) | lo);
}

static inline __mmask16 as_if_norm3_sort16(__m512d B, bool closed,
                                           __m512 x, __m512 y, __m512 z) {
    __m512i mag = _mm512_set1_epi32(0x7fffffff);
    __m512i u = _mm512_and_si512(_mm512_castps_si512(x), mag);
    __m512i v = _mm512_and_si512(_mm512_castps_si512(y), mag);
    __m512i w = _mm512_and_si512(_mm512_castps_si512(z), mag);
    __m512i m = _mm512_min_epi32(u, v), n = _mm512_max_epi32(u, v);
    __m512 a = _mm512_castsi512_ps(_mm512_max_epi32(n, w));
    __m512 b = _mm512_castsi512_ps(_mm512_min_epi32(n, _mm512_max_epi32(m, w)));
    __m512 c = _mm512_castsi512_ps(_mm512_min_epi32(m, w));
    __mmask8 lo = as_if_norm3_order8(B, closed, as_if_norm3_lower(a),
                                    as_if_norm3_lower(b), as_if_norm3_lower(c));
    __mmask8 hi = as_if_norm3_order8(B, closed, as_if_norm3_upper(a),
                                    as_if_norm3_upper(b), as_if_norm3_upper(c));
    return (__mmask16)((hi << 8) | lo);
}

enum as_if_norm3_method { AS_IF_NORM3_SPLIT, AS_IF_NORM3_SORT, AS_IF_NORM3_GUARD };

// For finite cuts in range, test the rounded binary32 residual against
// 1.5 ulps of the rounded cut. The final rounding is monotone. Only the
// cut conversion and the first two FMAs need half-ulp allowances.
static inline __mmask16 as_if_norm3_guard16(__m512d B, bool closed,
                                             __m512 cut, __m512 bound,
                                             __m512 x, __m512 y, __m512 z) {
    __m512 d = _mm512_fmsub_ps(x, x, cut);
    d = _mm512_fmadd_ps(y, y, d);
    d = _mm512_fmadd_ps(z, z, d);
    // Two ordered tests, as in HybridNorm.guarded. Both comparisons
    // fail on an unordered residual, so those lanes get the exact test.
    __m512 negative = _mm512_xor_ps(bound, _mm512_set1_ps(-0.0f));
    __mmask16 answer = _mm512_cmp_ps_mask(d, negative, _CMP_LT_OQ);
    __mmask16 reject = _mm512_cmp_ps_mask(bound, d, _CMP_LT_OQ);
    __mmask16 amb = (__mmask16)~(answer | reject);
    AS_IF_NORM3_NOTE(inside, amb);
    AS_IF_NORM3_NOTE(outside, (__mmask16)~amb);
    if (__builtin_expect(amb != 0, 0)) {
        __mmask16 exact = as_if_norm3_split16(B, closed, x, y, z);
        answer |= exact & amb;
    }
    return answer;
}

// Write ceil(n/16) masks. Bit j in a mask corresponds to element 16*i+j.
// Any unused high bits are zero. Input arrays may overlap one another.
// The masks must not overlap the inputs. No tail padding is required.
static inline void as_if_norm3_masks(as_if_norm3_plan p, enum as_if_norm3_method method,
                                     const float *x, const float *y, const float *z,
                                     uint16_t *masks, size_t n) {
    size_t i = 0;
    if (p.kind == AS_IF_NORM3_FINITE_CUT) {
        __m512d B = _mm512_set1_pd(p.cut);
        if (method == AS_IF_NORM3_GUARD && p.cut >= 0x1p-102 && p.cut <= 0x1p125) {
            float d = (float)p.cut;
            uint32_t e = as_if_norm3_word(d) >> 23;
            __m512 cut = _mm512_set1_ps(d);
            __m512 bound = _mm512_set1_ps(as_if_norm3_value(((e - 23u) << 23) | 0x400000u));
            for (; n - i >= 16; i += 16)
                masks[i >> 4] = as_if_norm3_guard16(B, p.closed, cut, bound,
                        _mm512_loadu_ps(x + i), _mm512_loadu_ps(y + i), _mm512_loadu_ps(z + i));
        } else {
            for (; n - i >= 16; i += 16) {
                __m512 a = _mm512_loadu_ps(x + i), b = _mm512_loadu_ps(y + i);
                __m512 c = _mm512_loadu_ps(z + i);
                masks[i >> 4] = method == AS_IF_NORM3_SORT
                    ? as_if_norm3_sort16(B, p.closed, a, b, c)
                    : as_if_norm3_split16(B, p.closed, a, b, c);
            }
        }
    }
    while (i < n) {
        size_t j = i >> 4;
        uint16_t result = 0;
        for (unsigned bit = 0; bit < 16 && i < n; bit++, i++)
            if (as_if_norm3_split(p, x[i], y[i], z[i])) result |= (uint16_t)(1u << bit);
        masks[j] = result;
    }
}

#endif
