#ifndef AS_IF_UP_INVERSE_H
#define AS_IF_UP_INVERSE_H

#include "staged_root.h"

/* Correctly rounded 1/x on [2^-126,2^126), binary32. Require nearest
 * even, gradual underflow and |x*r - 1| <= 2^-14 for the estimate.
 * Only the first update is rounded upward, with AVX-512 embedded
 * rounding, so the rounding mode is never changed. No flags,
 * traps or errno observations. */
static inline __m512 asif_inverse_update(__m512 x, __m512 r) {
    __m512 one = _mm512_set1_ps(1.0f);
    __m512 d = _mm512_fnmadd_ps(x, r, one);
    __m512 g = _mm512_fmadd_round_ps(r, d, r, _MM_FROUND_TO_POS_INF | _MM_FROUND_NO_EXC);
    return _mm512_fmadd_ps(g, _mm512_fnmadd_ps(x, g, one), g);
}

static inline __m512 asif_inverse_positive(__m512 x) {
    return asif_inverse_update(x, _mm512_rcp14_ps(x));
}

static inline __m512 asif_inverse(__m512 x) {
    const __m512i sign = _mm512_set1_epi32((int)0x80000000u);
    __m512i u = _mm512_castps_si512(x);
    __m512i mag = _mm512_andnot_si512(sign, u);
    __m512i offset = _mm512_sub_epi32(mag, _mm512_set1_epi32(0x00800000));
    if (__builtin_expect(_mm512_cmpge_epu32_mask(offset, _mm512_set1_epi32(0x7e000000)) != 0, 0))
        return _mm512_div_ps(_mm512_set1_ps(1.0f), x);
    __m512 r = asif_inverse_positive(_mm512_castsi512_ps(mag));
    return _mm512_castsi512_ps(_mm512_or_si512(_mm512_castps_si512(r), _mm512_and_si512(u, sign)));
}

/* Square roots of finite strictly positive binary32 numbers are
 * far inside the reciprocal domain even for subnormal inputs. */
static inline __m512 asif_staged_partial(__m512 x) {
    return asif_inverse_positive(_mm512_sqrt_ps(x));
}

/* VFIXUPIMMPS selects by the class of the rounded root. Copy quiet
 * NaNs, turn either zero into a signed infinity and +inf into +0.
 * Keep the computed value on finite positive roots. */
static inline __m512 asif_staged_fixup(__m512 x) {
    __m512 root = _mm512_sqrt_ps(x);
    __m512 z = asif_inverse_positive(root);
    return _mm512_fixupimm_ps(z, root, _mm512_set1_epi32(0x00800611), 0);
}

/* Shared square-root estimate. The bias is applied to a rounded
 * residual, strictly between u^2 and 1.5u^2 with u=2^-24. */
static inline __m512 asif_staged_bias_positive(__m512 x) {
    __m512 g;
    __m512 y = asif_root_update(x, _mm512_rsqrt14_ps(x), &g);
    __m512 d = _mm512_fnmadd_ps(g, y, _mm512_set1_ps(1.0f));
    return _mm512_fmadd_ps(g, _mm512_add_ps(d, _mm512_set1_ps(0x1.4p-48f)), g);
}

static inline __m512 asif_staged_bias(__m512 x) {
    if (__builtin_expect(asif_staged_exception(x) != 0, 0))
        return _mm512_div_ps(_mm512_set1_ps(1.0f), _mm512_sqrt_ps(x));
    return asif_staged_bias_positive(x);
}
#endif
