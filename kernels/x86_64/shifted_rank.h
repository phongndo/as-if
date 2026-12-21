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

static inline __m512i asif_child16(__m512i key, __m512i i, __m512i pivot) {
    __m512i left = _mm512_add_epi32(i, i);
    return _mm512_mask_add_epi32(left, _mm512_cmpgt_epu32_mask(key, pivot), left,
                                 _mm512_set1_epi32(1));
}

/* Each vector of 16 queries needs one register lookup at each of
 * levels 1..5. The last level selects from two 32-word tables.
 * The exit indices are 128+max(count-1,0), even with duplicate cutoffs. */
static inline __m512i asif_heap_lookup(__m512i k, const uint32_t *h) {
    const __m512i one = _mm512_set1_epi32(1);
    __m512i top = _mm512_loadu_si512(h);
    __m512i i = asif_child16(k, one, _mm512_set1_epi32((int)h[1]));
    i = asif_child16(k, i, _mm512_permutexvar_epi32(i, top));
    i = asif_child16(k, i, _mm512_permutexvar_epi32(i, top));
    i = asif_child16(k, i, _mm512_permutexvar_epi32(i, top));
    i = asif_child16(k, i, _mm512_permutexvar_epi32(i, _mm512_loadu_si512(h + 16)));
    i = asif_child16(k, i, _mm512_permutex2var_epi32(_mm512_loadu_si512(h + 32), i,
                                                   _mm512_loadu_si512(h + 48)));
    __m512i lo = _mm512_permutex2var_epi32(_mm512_loadu_si512(h + 64), i,
                                           _mm512_loadu_si512(h + 80));
    __m512i hi = _mm512_permutex2var_epi32(_mm512_loadu_si512(h + 96), i,
                                           _mm512_loadu_si512(h + 112));
    __mmask16 last = _mm512_cmpge_epi32_mask(i, _mm512_set1_epi32(96));
    i = asif_child16(k, i, _mm512_mask_blend_epi32(last, lo, hi));
    __mmask16 nonzero = _mm512_cmpgt_epu32_mask(k, _mm512_set1_epi32((int)h[0]));
    i = _mm512_sub_epi32(i, _mm512_set1_epi32(128));
    return _mm512_mask_add_epi32(i, nonzero, i, one);
}

static inline void asif_heap_count(const float *restrict x, const uint32_t *restrict heap,
                                   uint32_t *restrict dst, size_t n) {
    size_t i = 0;
#if defined(__clang__)
#pragma clang loop unroll_count(4)
#endif
    for (; i + 16 <= n; i += 16)
        _mm512_storeu_si512(dst + i, asif_heap_lookup(asif_keys16(_mm512_loadu_ps(x+i)), heap));
    if (i < n) {
        __mmask16 live = (__mmask16)((1u << (n - i)) - 1u);
        __m512i k = asif_keys16(_mm512_maskz_loadu_ps(live, x+i));
        _mm512_mask_storeu_epi32(dst + i, live, asif_heap_lookup(k, heap));
    }
}

#endif
