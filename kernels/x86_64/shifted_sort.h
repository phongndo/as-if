#ifndef ASIF_X86_SHIFTED_SORT_H
#define ASIF_X86_SHIFTED_SORT_H

#include "shifted_rank.h"

/* Bitonic compare-exchange on unsigned keys. First exchange each lane
 * i with i XOR stride, then take max in the lanes selected by hi. */
#define ASIF_SORT_INLINE static inline __attribute__((always_inline))
ASIF_SORT_INLINE __m512i asif_exchange(__m512i x, __m512i other, __mmask16 hi) {
    return _mm512_mask_max_epu32(_mm512_min_epu32(x, other), hi, x, other);
}

ASIF_SORT_INLINE __m512i asif_finish16(__m512i x) {
    x = asif_exchange(x, _mm512_shuffle_i32x4(x, x, 0x4e), 0xff00);
    x = asif_exchange(x, _mm512_shuffle_i32x4(x, x, 0xb1), 0xf0f0);
    x = asif_exchange(x, _mm512_shuffle_epi32(x, 0x4e), 0xcccc);
    return asif_exchange(x, _mm512_shuffle_epi32(x, 0xb1), 0xaaaa);
}

ASIF_SORT_INLINE __m512i asif_sort16(__m512i x) {
    x = asif_exchange(x, _mm512_shuffle_epi32(x, 0xb1), 0x6666);
    x = asif_exchange(x, _mm512_shuffle_epi32(x, 0x4e), 0x3c3c);
    x = asif_exchange(x, _mm512_shuffle_epi32(x, 0xb1), 0x5a5a);
    x = asif_exchange(x, _mm512_shuffle_i32x4(x, x, 0xb1), 0x0ff0);
    x = asif_exchange(x, _mm512_shuffle_epi32(x, 0x4e), 0x33cc);
    x = asif_exchange(x, _mm512_shuffle_epi32(x, 0xb1), 0x55aa);
    return asif_finish16(x);
}

/* Merge two ascending runs of W vectors each, W in {1,2,4}. */
ASIF_SORT_INLINE void asif_merge16(__m512i *v, unsigned w) {
    const __m512i reverse = _mm512_setr_epi32(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);
    __m512i hi[4];
    for (unsigned i = 0; i < w; i++) {
        __m512i right = _mm512_permutexvar_epi32(reverse, v[2 * w - 1 - i]);
        hi[i] = _mm512_max_epu32(v[i], right);
        v[i] = _mm512_min_epu32(v[i], right);
    }
    for (unsigned i = 0; i < w; i++)
        v[w + i] = hi[i];
    for (unsigned j = w / 2; j; j /= 2)
        for (unsigned i = 0; i < 2 * w; ++i)
            if (!(i & j)) {
                __m512i a = v[i], b = v[i + j];
                v[i] = _mm512_min_epu32(a, b);
                v[i + j] = _mm512_max_epu32(a, b);
            }
    for (unsigned i = 0; i < 2 * w; ++i)
        v[i] = asif_finish16(v[i]);
}

ASIF_SORT_INLINE void asif_sort64(__m512i *v) {
    for (unsigned i = 0; i < 4; ++i)
        v[i] = asif_sort16(v[i]);
    asif_merge16(v, 1);
    asif_merge16(v + 2, 1);
    asif_merge16(v, 2);
}

/* For offsets, NaN and +infinity both always fail. A query NaN
 * would instead have key zero. Collapse signed zeros in either role. */
ASIF_SORT_INLINE __m512i asif_offset_keys(__m512 y) {
    __m512i u = _mm512_castps_si512(y);
    __mmask16 nan = _mm512_cmpgt_epu32_mask(_mm512_slli_epi32(u, 1), _mm512_set1_epi32(-16777216));
    return _mm512_mask_mov_epi32(asif_ordered16(u), nan, _mm512_set1_epi32(-8388608));
}

ASIF_SORT_INLINE __m512 asif_offset_values(__m512i k) {
    __m512i zero = _mm512_setzero_si512();
    return _mm512_castsi512_ps(
        _mm512_mask_sub_epi32(_mm512_xor_si512(k, _mm512_set1_epi32(INT32_MIN)),
                              _mm512_cmpge_epi32_mask(k, zero), zero, k));
}

/* Sort before taking the two preimages when ordered is nonzero.
 * Both maps from offset to last-false key are nondecreasing. */
ASIF_SORT_INLINE void asif_network_heap(const float *y, uint32_t *heap, int ordered) {
    __m512i v[8];
    if (ordered) {
        for (unsigned i = 0; i < 4; ++i)
            v[i] = asif_offset_keys(_mm512_loadu_ps(y + 16 * i));
        asif_sort64(v);
        for (unsigned i = 0; i < 4; ++i)
            asif_directed_cuts(asif_offset_values(v[i]), v + i, v + 4 + i);
    } else {
        for (unsigned i = 0; i < 4; ++i)
            asif_directed_cuts(_mm512_loadu_ps(y + 16 * i), v + i, v + 4 + i);
        asif_sort64(v);
        asif_sort64(v + 4);
    }
    asif_merge16(v, 4);
    uint32_t sorted[128];
    for (unsigned i = 0; i < 8; ++i)
        _mm512_storeu_si512(sorted + 16 * i, v[i]);
    asif_heap128(sorted, heap);
}

#undef ASIF_SORT_INLINE
#endif
