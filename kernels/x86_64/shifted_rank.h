#ifndef ASIF_X86_SHIFTED_RANK_H
#define ASIF_X86_SHIFTED_RANK_H

#include "../shifted_counts.h"

/* The first element is the smallest cutoff. For i >= 1 level d has
 * heap indices i in [2^d, 2^(d+1)). Its probe at i is the sorted key
 * with subscript (2*(i-2^d)+1) << (6-d). */
static inline void asif_heap128(const uint32_t *restrict sorted, uint32_t *restrict heap) {
    heap[0] = sorted[0];
    for (unsigned width = 1; width < 128; width *= 2)
        for (unsigned lane = 0; lane < width; ++lane)
            heap[width + lane] = sorted[(2 * lane + 1) * (64 / width)];
}

static inline void asif_shifted_heap(const float *x, uint32_t *heap) {
    uint32_t sorted[128];
    asif_directed_prepare(x, sorted);
    asif_heap128(sorted, heap);
}

static inline __m512i asif_keys16(__m512 x) {
    __m512i u = _mm512_castps_si512(x);
    __mmask16 ordered = _mm512_cmple_epu32_mask(_mm512_slli_epi32(u, 1),
                                                _mm512_set1_epi32(-16777216));
    return _mm512_maskz_mov_epi32(ordered, asif_ordered16(u));
}

/* In floating mode k and the heap contain binary32 words. All
 * decoded cutoffs are ordered. Query NaNs fail every comparison. */
#define ASIF_LOOKUP_INLINE static inline __attribute__((always_inline))
ASIF_LOOKUP_INLINE __mmask16 asif_after16(__m512i k, __m512i pivot, int floating) {
    if (floating)
        return _mm512_cmp_ps_mask(_mm512_castsi512_ps(k), _mm512_castsi512_ps(pivot),
                                  _CMP_GT_OQ);
    return _mm512_cmpgt_epu32_mask(k, pivot);
}

ASIF_LOOKUP_INLINE __m512i asif_child16(__m512i key, __m512i i, __m512i pivot, int floating) {
    __m512i left = _mm512_add_epi32(i, i);
    return _mm512_mask_add_epi32(left, asif_after16(key, pivot, floating), left,
                                 _mm512_set1_epi32(1));
}

/* Each vector of 16 queries needs one register lookup at each of
 * levels 1..5. The last level selects from two 32-word tables.
 * The exit indices are 128+max(count-1,0), even with duplicate cutoffs.
 * upper=1 evaluates pivots 2 and 3 ahead of the level-1 decision. */
ASIF_LOOKUP_INLINE __m512i asif_lookup_mode(__m512i k, const uint32_t *h,
                                            int floating, int upper) {
    const __m512i one = _mm512_set1_epi32(1);
    __m512i top = _mm512_loadu_si512(h);
    __m512i i;
    if (upper) {
        __mmask16 right = asif_after16(k, _mm512_set1_epi32((int)h[1]), floating);
        __mmask16 a = asif_after16(k, _mm512_set1_epi32((int)h[2]), floating);
        __mmask16 b = asif_after16(k, _mm512_set1_epi32((int)h[3]), floating);
        __m512i base = _mm512_mask_blend_epi32(right, _mm512_set1_epi32(4), _mm512_set1_epi32(6));
        i = _mm512_mask_add_epi32(base, (~right & a) | (right & b), base, one);
    } else {
        i = asif_child16(k, one, _mm512_set1_epi32((int)h[1]), floating);
        i = asif_child16(k, i, _mm512_permutexvar_epi32(i, top), floating);
    }
    i = asif_child16(k, i, _mm512_permutexvar_epi32(i, top), floating);
    i = asif_child16(k, i, _mm512_permutexvar_epi32(i, top), floating);
    i = asif_child16(k, i, _mm512_permutexvar_epi32(i, _mm512_loadu_si512(h + 16)), floating);
    i = asif_child16(k, i, _mm512_permutex2var_epi32(_mm512_loadu_si512(h + 32), i,
                                                   _mm512_loadu_si512(h + 48)), floating);
    __m512i lo = _mm512_permutex2var_epi32(_mm512_loadu_si512(h + 64), i,
                                           _mm512_loadu_si512(h + 80));
    __m512i hi = _mm512_permutex2var_epi32(_mm512_loadu_si512(h + 96), i,
                                           _mm512_loadu_si512(h + 112));
    __mmask16 last = _mm512_cmpge_epi32_mask(i, _mm512_set1_epi32(96));
    i = asif_child16(k, i, _mm512_mask_blend_epi32(last, lo, hi), floating);
    __mmask16 nonzero = asif_after16(k, _mm512_set1_epi32((int)h[0]), floating);
    i = _mm512_sub_epi32(i, _mm512_set1_epi32(128));
    return _mm512_mask_add_epi32(i, nonzero, i, one);
}

ASIF_LOOKUP_INLINE __m512i asif_heap_lookup(__m512i k, const uint32_t *h) {
    return asif_lookup_mode(k, h, 0, 0);
}

ASIF_LOOKUP_INLINE __m512i asif_query16(__m512 v, int floating) {
    return floating ? _mm512_castps_si512(v) : asif_keys16(v);
}

ASIF_LOOKUP_INLINE void asif_count_mode(const float *restrict x, const uint32_t *restrict heap,
                                        uint32_t *restrict dst, size_t n, int floating, int upper) {
    size_t i = 0;
#if defined(__clang__)
#pragma clang loop unroll_count(4)
#endif
    for (; i + 16 <= n; i += 16) {
        __m512i k = asif_query16(_mm512_loadu_ps(x+i), floating);
        _mm512_storeu_si512(dst + i, asif_lookup_mode(k, heap, floating, upper));
    }
    if (i < n) {
        __mmask16 live = (__mmask16)((1u << (n - i)) - 1u);
        __m512i k = asif_query16(_mm512_maskz_loadu_ps(live, x+i), floating);
        _mm512_mask_storeu_epi32(dst + i, live, asif_lookup_mode(k, heap, floating, upper));
    }
}

static inline void asif_heap_count(const float *restrict x, const uint32_t *restrict heap,
                                   uint32_t *restrict dst, size_t n) {
    asif_count_mode(x, heap, dst, n, 0, 0);
}

#undef ASIF_LOOKUP_INLINE
#endif
