#ifndef AS_IF_LIFT_ROOT_H
#define AS_IF_LIFT_ROOT_H

#include "up_inverse.h"

/* Preserve the native result, gradual underflow, nearest even, no FP
 * status or traps. See AsIf/Optimizations/LiftRoot.lean. All special
 * values, both zeros and negative words remain on the native path in
 * the three numerator variants. */
static inline __mmask16 asif_tiny_root_lanes(__m512 x) {
    __m512i shifted = _mm512_sub_epi32(_mm512_castps_si512(x), _mm512_set1_epi32(1));
    return _mm512_cmplt_epu32_mask(shifted, _mm512_set1_epi32(0x007fffff));
}

/* A positive subnormal x = w*2^-149 becomes the exact integer 2*w. */
static inline __m512 asif_convert_tiny(__m512 x, __mmask16 small) {
    __m512i twice = _mm512_slli_epi32(_mm512_castps_si512(x), 1);
    return _mm512_mask_cvtepi32_ps(x, small, twice);
}

static inline __m512 asif_staged_lift(__m512 x) {
    __mmask16 small = asif_tiny_root_lanes(x);
    __m512 y = asif_convert_tiny(x, small);
    __m512 numerator = _mm512_mask_mov_ps(_mm512_set1_ps(1), small, _mm512_set1_ps(0x1p75f));
    return _mm512_div_ps(numerator, _mm512_sqrt_ps(y));
}

/* On these same lanes (1+w*2^-23)-1 is exact. */
static inline __m512 asif_staged_subtract(__m512 x) {
    __mmask16 small = asif_tiny_root_lanes(x);
    __m512 one = _mm512_set1_ps(1);
    __m512i v = _mm512_or_si512(_mm512_castps_si512(x), _mm512_castps_si512(one));
    __m512 y = _mm512_mask_sub_ps(x, small, _mm512_castsi512_ps(v), one);
    __m512 numerator = _mm512_mask_mov_ps(one, small, _mm512_set1_ps(0x1p63f));
    return _mm512_div_ps(numerator, _mm512_sqrt_ps(y));
}

/* Equivalent scaling, still using a subnormal arithmetic input. */
static inline __m512 asif_staged_scale(__m512 x) {
    __mmask16 small = asif_tiny_root_lanes(x);
    __m512 y = _mm512_mask_mul_ps(x, small, x, _mm512_set1_ps(0x1p126f));
    __m512 numerator = _mm512_mask_mov_ps(_mm512_set1_ps(1), small, _mm512_set1_ps(0x1p63f));
    return _mm512_div_ps(numerator, _mm512_sqrt_ps(y));
}

static inline __m512 asif_sqrt_lift(__m512 x) {
    __mmask16 small = asif_tiny_root_lanes(x);
    __m512i v = _mm512_castps_si512(_mm512_sqrt_ps(asif_convert_tiny(x, small)));
    return _mm512_castsi512_ps(_mm512_mask_sub_epi32(v, small, v, _mm512_set1_epi32(75 << 23)));
}

/* Restore the same power of two after the reciprocal update. */
static inline __m512 asif_staged_combined(__m512 x) {
    __mmask16 small = asif_tiny_root_lanes(x);
    __m512 z = asif_staged_fixup(asif_convert_tiny(x, small));
    return _mm512_mask_mul_ps(z, small, z, _mm512_set1_ps(0x1p75f));
}

static inline __m512 asif_staged_adaptive(__m512 x) {
    if (__builtin_expect(asif_tiny_root_lanes(x) != 0, 0))
        return asif_staged_lift(x);
    return asif_staged_fixup(x);
}

/* Keep the estimate on special roots. VRCP14PS already produces the
 * desired signed infinity, positive zero or quiet NaN in those lanes.
 * The two inactive updates use their addend as merge source. */
static inline __m512 asif_staged_masked(__m512 x) {
    __m512i shifted = _mm512_sub_epi32(_mm512_castps_si512(x), _mm512_set1_epi32(1));
    __mmask16 positive = _mm512_cmplt_epu32_mask(shifted, _mm512_set1_epi32(0x7f7fffff));
    __m512 one = _mm512_set1_ps(1);
    __m512 y = _mm512_sqrt_ps(x);
    __m512 r = _mm512_rcp14_ps(y);
    __m512 d = _mm512_fnmadd_ps(y, r, one);
    __m512 g =
        _mm512_mask_fmadd_round_ps(r, positive, d, r, _MM_FROUND_TO_POS_INF | _MM_FROUND_NO_EXC);
    return _mm512_mask_fmadd_ps(g, positive, _mm512_fnmadd_ps(y, g, one), g);
}

#endif
