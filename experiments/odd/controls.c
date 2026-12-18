/* Independent AVX-512 implementations used as performance controls.
 * All tails are masked. The "single" control intentionally rounds twice. */
#include <immintrin.h>
#include <stdint.h>

enum method { pair, screen, integer, single };

static inline __m512 wide(__m256i x, int bf) {
    if (!bf) return _mm512_cvtph_ps(x);
    return _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_cvtepu16_epi32(x), 16));
}

static inline __m512 directed(__m512 a, __m512 b, __m512 c) {
    __m512 lo = _mm512_fmadd_round_ps(a, b, c, _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC);
    __m512 hi = _mm512_fmadd_round_ps(a, b, c, _MM_FROUND_TO_POS_INF | _MM_FROUND_NO_EXC);
    __mmask16 odd = _mm512_test_epi32_mask(_mm512_castps_si512(lo), _mm512_set1_epi32(1));
    return _mm512_mask_blend_ps(odd, hi, lo);
}

/* If nearest rounding to binary32 did not land on a narrow midpoint,
 * it cannot change which side of that midpoint the exact value is on.
 * Conservatively take the slow path throughout the half subnormal range. */
static inline __mmask16 uncertain(__m512 s, int bf) {
    const int half_step = bf ? 0x8000 : 0x1000;
    __m512i u = _mm512_castps_si512(s);
    __mmask16 mid = _mm512_cmpeq_epi32_mask(
        _mm512_and_si512(u, _mm512_set1_epi32(half_step * 2 - 1)), _mm512_set1_epi32(half_step));
    if (bf) return mid;
    return mid | _mm512_cmplt_epu32_mask(_mm512_and_si512(u, _mm512_set1_epi32(0x7fffffff)),
                                         _mm512_set1_epi32(0x38800000));
}

static inline __m256i narrow(__m512 s, int bf, enum method m) {
    if (!bf) return _mm512_cvtps_ph(s, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512i u = _mm512_castps_si512(s);
    if (m == integer) {
        __m512i even = _mm512_and_si512(_mm512_srli_epi32(u, 16), _mm512_set1_epi32(1));
        __m512i add = _mm512_add_epi32(_mm512_set1_epi32(0x7fff), even);
        // Retain the leading bits of the quiet NaN from the FMA.
        __m512i r = _mm512_mask_add_epi32(u, _mm512_cmp_ps_mask(s, s, _CMP_ORD_Q), u, add);
        return _mm512_cvtepi32_epi16(_mm512_srli_epi32(r, 16));
    }
    __mmask16 tiny = _mm512_testn_epi32_mask(u, _mm512_set1_epi32(0x7f800000));
    __m512i v = _mm512_mask_add_epi32(u, tiny, u, _mm512_set1_epi32(0x800000));
    __m256i r = (__m256i)_mm512_cvtneps_pbh(_mm512_castsi512_ps(v));
    return _mm256_mask_sub_epi16(r, tiny, r, _mm256_set1_epi16(128));
}

static inline __m256i block(__m256i x, __m256i y, __m256i z, int bf, enum method m) {
    __m512 a = wide(x, bf), b = wide(y, bf), c = wide(z, bf);
    if (m == single || m == screen) {
        __m512 s = _mm512_fmadd_ps(a, b, c);
        if (m == single || !uncertain(s, bf))
            return narrow(s, bf, m);
    }
    return narrow(directed(a, b, c), bf, m);
}

static inline __attribute__((always_inline)) void
rows(const uint16_t *restrict a, const uint16_t *restrict b, const uint16_t *restrict c,
     uint16_t *restrict dst, size_t n, int bf, enum method m) {
    size_t i = 0;
    for (; n - i >= 16; i += 16) {
        __m256i r = block(_mm256_loadu_si256((const __m256i *)(a + i)),
                          _mm256_loadu_si256((const __m256i *)(b + i)),
                          _mm256_loadu_si256((const __m256i *)(c + i)), bf, m);
        _mm256_storeu_si256((__m256i *)(dst + i), r);
    }
    if (i < n) {
        __mmask16 k = (1u << (n - i)) - 1;
        __m256i r = block(_mm256_maskz_loadu_epi16(k, a + i), _mm256_maskz_loadu_epi16(k, b + i),
                          _mm256_maskz_loadu_epi16(k, c + i), bf, m);
        _mm256_mask_storeu_epi16(dst + i, k, r);
    }
}

#define ROW(method, type, bf)                                                    \
void method##_##type##_fma(const uint16_t *restrict a, const uint16_t *restrict b,\
                           const uint16_t *restrict c, uint16_t *restrict out,    \
                           size_t n) { rows(a, b, c, out, n, bf, method); }

ROW(pair, half, 0)
ROW(pair, bfloat, 1)
ROW(screen, half, 0)
ROW(screen, bfloat, 1)
ROW(integer, bfloat, 1)
ROW(single, half, 0)
ROW(single, bfloat, 1)
