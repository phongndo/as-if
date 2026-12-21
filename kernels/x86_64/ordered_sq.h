// Included by ../ordered_sq.h. Intrinsics implement wrapping additions,
// including the very last horizontal add. Some reduce_add_epi32 headers
// express that last step as signed scalar arithmetic.
AS_IF_SQ_INLINE uint32_t as_if_sq_sum8(__m256i v) {
    __m128i s = _mm_add_epi32(_mm256_castsi256_si128(v), _mm256_extracti128_si256(v, 1));
    s = _mm_add_epi32(s, _mm_srli_si128(s, 8));
    s = _mm_add_epi32(s, _mm_srli_si128(s, 4));
    return (uint32_t)_mm_cvtsi128_si32(s);
}

#if defined(__AVX512F__)
#define AS_IF_SQ_ISA "avx512"
AS_IF_SQ_INLINE uint32_t as_if_sq_block(const float *x, unsigned n, uint32_t b,
                                        uint32_t j, enum as_if_sq_mode mode) {
    __m512 first = _mm512_set1_ps(as_if_sq_float(b));
    __m512 second = _mm512_set1_ps(as_if_sq_float(b + 1));
    __m512i limit = _mm512_set1_epi32((int)(b + AS_IF_SQ_N));
    __m512i sum = _mm512_setzero_si512(), ok = _mm512_set1_epi32(-1);
    __m512i one = _mm512_set1_epi32(1);
    uint64_t t = 0, odd = 0;
    for (unsigned i = 0; i < n; i += 16) {
        __m512 v = _mm512_loadu_ps(x + i);
        __m512i r = _mm512_castps_si512(_mm512_fmadd_ps(v, v, first));
        sum = _mm512_add_epi32(sum, _mm512_min_epu32(r, limit));
        if (mode == AS_IF_SQ_SINGLE) continue;
        __m512i o = _mm512_castps_si512(_mm512_fmadd_ps(v, v, second));
        if (mode == AS_IF_SQ_CHECK) {
            ok = _mm512_ternarylogic_epi32(ok, r, o, 0xe0); // ok &= r | o
        } else {
            t |= (uint64_t)_mm512_test_epi32_mask(r, one) << i;
            odd |= (uint64_t)_mm512_test_epi32_mask(o, one) << i;
        }
    }
    if (mode == AS_IF_SQ_CHECK && _mm512_test_epi32_mask(ok, one) != 0xffff) return AS_IF_SQ_N;
    __m256i halves = _mm256_add_epi32(_mm512_castsi512_si256(sum), _mm512_extracti64x4_epi64(sum, 1));
    uint32_t q = j + as_if_sq_sum8(halves) - b * n;
    return mode == AS_IF_SQ_PACK ? as_if_sq_finish(q, t, odd, j, n) : q;
}
#else
#define AS_IF_SQ_ISA "avx2"
AS_IF_SQ_INLINE unsigned as_if_sq_mask(__m256i v) {
    return (unsigned)_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_slli_epi32(v, 31)));
}

AS_IF_SQ_INLINE uint32_t as_if_sq_block(const float *x, unsigned n, uint32_t b,
                                        uint32_t j, enum as_if_sq_mode mode) {
    __m256 first = _mm256_set1_ps(as_if_sq_float(b));
    __m256 second = _mm256_set1_ps(as_if_sq_float(b + 1));
    __m256i limit = _mm256_set1_epi32((int)(b + AS_IF_SQ_N));
    __m256i sum = _mm256_setzero_si256(), ok = _mm256_set1_epi32(-1);
    uint64_t t = 0, odd = 0;
    for (unsigned i = 0; i < n; i += 8) {
        __m256 v = _mm256_loadu_ps(x + i);
        __m256i r = _mm256_castps_si256(_mm256_fmadd_ps(v, v, first));
        sum = _mm256_add_epi32(sum, _mm256_min_epu32(r, limit));
        if (mode == AS_IF_SQ_SINGLE) continue;
        __m256i o = _mm256_castps_si256(_mm256_fmadd_ps(v, v, second));
        if (mode == AS_IF_SQ_CHECK) {
            ok = _mm256_and_si256(ok, _mm256_or_si256(r, o));
        } else {
            t |= (uint64_t)as_if_sq_mask(r) << i;
            odd |= (uint64_t)as_if_sq_mask(o) << i;
        }
    }
    if (mode == AS_IF_SQ_CHECK && as_if_sq_mask(ok) != 0xff) return AS_IF_SQ_N;
    uint32_t q = j + as_if_sq_sum8(sum) - b * n;
    return mode == AS_IF_SQ_PACK ? as_if_sq_finish(q, t, odd, j, n) : q;
}
#endif
