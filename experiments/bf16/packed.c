/* AVX-512 comparisons. Compile this translation unit for the target CPU;
 * check features before entry. No typed floating point input is needed. */
#include "packed.h"
#include <immintrin.h>

static inline __m512i raw(__m512i a, __m512i b) {
    return (__m512i)_mm512_cvtne2ps_pbh(_mm512_castsi512_ps(b), _mm512_castsi512_ps(a));
}

/* Hand-vectorized exact integer algorithm. Detect both kinds of NaN
 * without an exception, then pack the high halves from two vectors. */
static inline __m512i rounded(__m512i x) {
    __mmask16 nan = _mm512_fpclass_ps_mask(_mm512_castsi512_ps(x), 0x81);
    __mmask16 odd = _mm512_test_epi32_mask(x, _mm512_set1_epi32(0x10000));
    __m512i y = _mm512_add_epi32(x, _mm512_set1_epi32(0x7fff));
    y = _mm512_mask_add_epi32(y, odd, y, _mm512_set1_epi32(1));
    return _mm512_mask_or_epi32(y, nan, x, _mm512_set1_epi32(0x400000));
}

static inline __m512i integer(__m512i a, __m512i b) {
    const __m512i odd = _mm512_set_epi16(
        63,61,59,57,55,53,51,49,47,45,43,41,39,37,35,33,
        31,29,27,25,23,21,19,17,15,13,11,9,7,5,3,1);
    return _mm512_permutex2var_epi16(rounded(a), odd, rounded(b));
}

static inline __mmask16 tiny(__m512i x) {
    return _mm512_testn_epi32_mask(x, _mm512_set1_epi32(0x7f800000));
}

static inline __m512i lift(__m512i a, __m512i b) {
    __mmask16 ka = tiny(a), kb = tiny(b);
    __m512i bump = _mm512_set1_epi32(0x800000);
    a = _mm512_mask_add_epi32(a, ka, a, bump);
    b = _mm512_mask_add_epi32(b, kb, b, bump);
    __m512i y = raw(a, b);
    return _mm512_mask_sub_epi16(y, _mm512_kunpackw(kb, ka), y, _mm512_set1_epi16(128));
}

static inline __m256i single(__m512i x) {
    __mmask16 mask = tiny(x);
    x = _mm512_mask_add_epi32(x, mask, x, _mm512_set1_epi32(0x800000));
    __m256i y = (__m256i)_mm512_cvtneps_pbh(_mm512_castsi512_ps(x));
    return _mm256_mask_sub_epi16(y, mask, y, _mm256_set1_epi16(128));
}

static inline __m512i adaptive(__m512i a, __m512i b) {
    if (__builtin_expect((tiny(a) | tiny(b)) != 0, 0)) return lift(a, b);
    return raw(a, b);
}

/* Avoid forming an out-of-array pointer even with all lanes masked off. */
#define DEFINE_PAIR(name, convert)                                                     \
void name(const uint32_t *restrict src, uint16_t *restrict dst, size_t n) {             \
    for (; n >= 32; n -= 32, src += 32, dst += 32) {                                  \
        __m512i a = _mm512_loadu_si512(src);                                           \
        __m512i b = _mm512_loadu_si512(src + 16);                                      \
        _mm512_storeu_si512(dst, convert(a, b));                                       \
    }                                                                                  \
    if (n) {                                                                           \
        __mmask32 k = (1u << n) - 1;                                                   \
        __m512i a = _mm512_maskz_loadu_epi32((__mmask16)k, src);                       \
        __m512i b = n > 16 ? _mm512_maskz_loadu_epi32(k >> 16, src + 16)               \
                           : _mm512_setzero_si512();                                   \
        _mm512_mask_storeu_epi16(dst, k, convert(a, b));                               \
    }                                                                                  \
}

DEFINE_PAIR(packed_integer, integer)
DEFINE_PAIR(packed_lift, lift)
DEFINE_PAIR(packed_adaptive, adaptive)
DEFINE_PAIR(packed_flush, raw)

void packed_single(const uint32_t *restrict src, uint16_t *restrict dst, size_t n) {
    for (; n >= 16; n -= 16, src += 16, dst += 16) {
        _mm256_storeu_si256((__m256i_u *)dst, single(_mm512_loadu_si512(src)));
    }
    if (n) {
        __mmask16 k = (1u << n) - 1;
        __m512i x = _mm512_maskz_loadu_epi32(k, src);
        _mm256_mask_storeu_epi16(dst, k, single(x));
    }
}
