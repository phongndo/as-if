#ifndef AS_IF_STAGED_ROOT_H
#define AS_IF_STAGED_ROOT_H

#include <immintrin.h>

/* Preserve two binary32 roundings: 1.0f / sqrtf(x). AVX-512F, nearest
 * even, gradual underflow, no observation of flags/traps. The arithmetic
 * path requires 2^-102 <= x < +inf and |seed*sqrt(x)-1| <= 2^-14.
 * Explicit FMA only. The checked entry uses the original pair of
 * instructions for a vector with any lane outside this input range. */
static inline __m512 asif_root_update(__m512 x, __m512 seed, __m512 *g) {
    const __m512 half = _mm512_set1_ps(0.5f);
    __m512 s = _mm512_mul_ps(x, seed);
    __m512 d = _mm512_fnmadd_ps(_mm512_mul_ps(seed, half), s, half);
    __m512 t = _mm512_fmadd_ps(s, d, s);
    *g = _mm512_fmadd_ps(seed, d, seed);
    return _mm512_fmadd_ps(_mm512_mul_ps(*g, half), _mm512_fnmadd_ps(t, t, x), t);
}

/* A Newton step on the rounded denominator can still round a step low.
 * Compare its signed product residual with m * 2^-25, where the
 * denominator has significand m in [1,2). Build this cut from the
 * denominator's fraction field. Both zero signs fail the signed test. */
static inline __m512 asif_finish_inverse(__m512 denominator, __m512 g) {
    const __m512 one = _mm512_set1_ps(1.0f);
    __m512 z = _mm512_fmadd_ps(g, _mm512_fnmadd_ps(g, denominator, one), g);
    __m512 error = _mm512_fnmadd_ps(z, denominator, one);
    __m512i cut = _mm512_or_si512(
        _mm512_and_si512(_mm512_castps_si512(denominator), _mm512_set1_epi32(0x007fffff)),
        _mm512_set1_epi32(0x33000000));
    __mmask16 bump = _mm512_cmpgt_epi32_mask(_mm512_castps_si512(error), cut);
    __m512i bits = _mm512_castps_si512(z);
    return _mm512_castsi512_ps(_mm512_mask_add_epi32(bits, bump, bits, _mm512_set1_epi32(1)));
}

static inline __m512 asif_staged_positive(__m512 x) {
    __m512 g;
    __m512 root = asif_root_update(x, _mm512_rsqrt14_ps(x), &g);
    return asif_finish_inverse(root, g);
}

static inline __mmask16 asif_staged_exception(__m512 x) {
    const __m512i lo = _mm512_set1_epi32(0x0c800000);
    __m512i shift = _mm512_sub_epi32(_mm512_castps_si512(x), lo);
    return _mm512_cmpge_epu32_mask(shift, _mm512_set1_epi32(0x7f800000 - 0x0c800000));
}

static inline __m512 asif_staged_root(__m512 x) {
    if (__builtin_expect(asif_staged_exception(x) != 0, 0))
        return _mm512_div_ps(_mm512_set1_ps(1.0f), _mm512_sqrt_ps(x));
    return asif_staged_positive(x);
}
#endif
