/* Directed residual control, for AVX-512F. Downward rounding keeps tiny
 * negative results strictly negative, so an ordered comparison suffices.
 * In particular, the sign of an exact zero is immaterial. */
#include "filters.h"
#include <immintrin.h>

#define RD (_MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC)

static inline __m128i compare32(__m512 u, __m512 v, int gt) {
    const __m512i zero = _mm512_setzero_si512(), one = _mm512_set1_epi32(1);
    const __m512i last = _mm512_set1_epi32(0x7f7fffff);
    __m512i b = _mm512_castps_si512(v);
    __m512i a = gt ? _mm512_min_epu32(_mm512_add_epi32(b, one), last)
                   : _mm512_sub_epi32(_mm512_max_epi32(b, zero), one);
    __m512 r = _mm512_fmsub_round_ps(_mm512_castsi512_ps(a), v, u, RD);
    __mmask16 valid = _mm512_cmp_ps_mask(u, _mm512_setzero_ps(), _CMP_GE_OQ);
    __mmask16 cmp = gt ? _mm512_cmp_ps_mask(r, _mm512_setzero_ps(), _CMP_LT_OQ)
                       : _mm512_cmp_ps_mask(r, _mm512_setzero_ps(), _CMP_GE_OQ);
    return _mm_maskz_mov_epi8(valid & cmp, _mm_set1_epi8(1));
}

static inline __m128i compare64(__m512d u, __m512d v, int gt) {
    const __m512i zero = _mm512_setzero_si512(), one = _mm512_set1_epi64(1);
    const __m512i last = _mm512_set1_epi64(0x7fefffffffffffff);
    __m512i b = _mm512_castpd_si512(v);
    __m512i a = gt ? _mm512_min_epu64(_mm512_add_epi64(b, one), last)
                   : _mm512_sub_epi64(_mm512_max_epi64(b, zero), one);
    __m512d r = _mm512_fmsub_round_pd(_mm512_castsi512_pd(a), v, u, RD);
    __mmask8 valid = _mm512_cmp_pd_mask(u, _mm512_setzero_pd(), _CMP_GE_OQ);
    __mmask8 cmp = gt ? _mm512_cmp_pd_mask(r, _mm512_setzero_pd(), _CMP_LT_OQ)
                      : _mm512_cmp_pd_mask(r, _mm512_setzero_pd(), _CMP_GE_OQ);
    return _mm_maskz_mov_epi8(valid & cmp, _mm_set1_epi8(1));
}

static inline void directed32(const float *x, const float *y, uint8_t *d, size_t n, int gt) {
    size_t i = 0;
    for (; n-i >= 16; i += 16)
        _mm_storeu_si128((__m128i *)(d+i), compare32(_mm512_loadu_ps(x+i), _mm512_loadu_ps(y+i), gt));
    if (i != n) {
        __mmask16 k = (__mmask16)((1u << (n-i))-1);
        _mm_mask_storeu_epi8(d+i, k, compare32(_mm512_maskz_loadu_ps(k, x+i),
                                               _mm512_maskz_loadu_ps(k, y+i), gt));
    }
}

static inline void directed64(const double *x, const double *y, uint8_t *d, size_t n, int gt) {
    size_t i = 0;
    for (; n-i >= 8; i += 8)
        _mm_storel_epi64((__m128i *)(d+i), compare64(_mm512_loadu_pd(x+i), _mm512_loadu_pd(y+i), gt));
    if (i != n) {
        __mmask8 k = (__mmask8)((1u << (n-i))-1);
        _mm_mask_storeu_epi8(d+i, k, compare64(_mm512_maskz_loadu_pd(k, x+i),
                                               _mm512_maskz_loadu_pd(k, y+i), gt));
    }
}

void rd_root32_lt(const float *x, const float *y, uint8_t *d, size_t n) {
    directed32(x, y, d, n, 0);
}
void rd_root32_gt(const float *x, const float *y, uint8_t *d, size_t n) {
    directed32(x, y, d, n, 1);
}
void rd_root64_lt(const double *x, const double *y, uint8_t *d, size_t n) {
    directed64(x, y, d, n, 0);
}
void rd_root64_gt(const double *x, const double *y, uint8_t *d, size_t n) {
    directed64(x, y, d, n, 1);
}
