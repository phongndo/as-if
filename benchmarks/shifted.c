/* One translation unit per comparison method. For every arm, the first
 * 64 rows of src are the reference offsets. The output must not alias. */
#include "../kernels/x86_64/shifted_sort.h"

#include "shifted_extra.h"

#if defined(OFFSETS)
static inline unsigned hits(__m512 x, __m512 y) {
    __m512 v = _mm512_sub_ps(x, y);
    __mmask16 a = _mm512_cmp_ps_mask(v, _mm512_set1_ps(ASIF_EXP_CUT), _CMP_GT_OQ);
    __mmask16 b = _mm512_cmp_ps_mask(v, _mm512_set1_ps(ASIF_LOG_CUT), _CMP_GT_OQ);
    return __builtin_popcount(a) + __builtin_popcount(b);
}
#elif defined(QUERIES)
static inline __m512i update(__m512i n, __m512 x, __m512 y) {
    __m512 v = _mm512_sub_ps(x, y);
    __mmask16 a = _mm512_cmp_ps_mask(v, _mm512_set1_ps(ASIF_EXP_CUT), _CMP_GT_OQ);
    __mmask16 b = _mm512_cmp_ps_mask(v, _mm512_set1_ps(ASIF_LOG_CUT), _CMP_GT_OQ);
    n = _mm512_mask_add_epi32(n, a, n, _mm512_set1_epi32(1));
    return _mm512_mask_add_epi32(n, b, n, _mm512_set1_epi32(1));
}
#elif defined(SEARCH)
static inline __m512i gather_rank(__m512i k, const uint32_t *cut) {
    __m512i i = _mm512_setzero_si512();
#pragma clang loop unroll(full)
    for (int stride = 64; stride; stride >>= 1) {
        __m512i j = _mm512_add_epi32(i, _mm512_set1_epi32(stride));
        __m512i pivot = _mm512_i32gather_epi32(j, cut, 4);
        i = _mm512_mask_mov_epi32(i, _mm512_cmpgt_epu32_mask(k, pivot), j);
    }
    __mmask16 nonzero = _mm512_cmpgt_epu32_mask(k, _mm512_set1_epi32((int)cut[0]));
    return _mm512_mask_add_epi32(i, nonzero, i, _mm512_set1_epi32(1));
}
#endif

void ARM(const float *restrict src, uint32_t *restrict dst, size_t n, const uint32_t *prepared) {
    (void)prepared;
#if defined(PLAIN)
    for (size_t i = 0; i < n; ++i) {
        uint32_t count = 0;
        for (size_t j = 0; j < 64; ++j) {
            float v = src[i] - src[j];
            count += (v > ASIF_EXP_CUT) + (v > ASIF_LOG_CUT);
        }
        dst[i] = count;
    }
#elif defined(LANES)
    for (size_t i = 0; i < n; i += 64) {
        __m512 x[4];
        __mmask16 live[4];
        __m512i e[4], l[4];
        for (unsigned t = 0; t < 4; ++t) {
            size_t left = i + 16 * t < n ? n - i - 16 * t : 0;
            live[t] = left >= 16 ? 0xffff : (__mmask16)((1u << left) - 1);
            x[t] = _mm512_maskz_loadu_ps(live[t], left ? src + i + 16 * t : src);
            e[t] = l[t] = _mm512_setzero_si512();
        }
        for (unsigned j = 0; j < 64; ++j) {
            __m512 y = _mm512_set1_ps(src[j]);
            for (unsigned t = 0; t < 4; ++t) {
                __m512 v = _mm512_sub_ps(x[t], y);
                __mmask16 a = _mm512_cmp_ps_mask(v, _mm512_set1_ps(ASIF_EXP_CUT), _CMP_GT_OQ);
                __mmask16 b = _mm512_cmp_ps_mask(v, _mm512_set1_ps(ASIF_LOG_CUT), _CMP_GT_OQ);
                e[t] = _mm512_mask_add_epi32(e[t], a, e[t], _mm512_set1_epi32(1));
                l[t] = _mm512_mask_add_epi32(l[t], b, l[t], _mm512_set1_epi32(1));
            }
        }
        for (unsigned t = 0; t < 4; ++t)
            if (live[t])
                _mm512_mask_storeu_epi32(dst + i + 16 * t, live[t], _mm512_add_epi32(e[t], l[t]));
    }
#elif defined(TWOHEAP) || defined(DIRECT)
    float h[64];
    direct_heap(src, h);
    size_t i = 0;
#if defined(__clang__)
#pragma clang loop unroll_count(2)
#endif
    for (; i + 16 <= n; i += 16)
        _mm512_storeu_si512(dst + i, double_rank(_mm512_loadu_ps(src + i), h));
    if (i < n) {
        __mmask16 live = (__mmask16)((1u << (n - i)) - 1);
        _mm512_mask_storeu_epi32(dst + i, live,
                                 double_rank(_mm512_maskz_loadu_ps(live, src + i), h));
    }
#elif defined(OFFSETS) || defined(PACKMASK)
    __m512 a = _mm512_loadu_ps(src), b = _mm512_loadu_ps(src + 16);
    __m512 c = _mm512_loadu_ps(src + 32), d = _mm512_loadu_ps(src + 48);
    for (size_t i = 0; i < n; ++i) {
        __m512 x = _mm512_set1_ps(src[i]);
#ifdef PACKMASK
        dst[i] = population(x, a, b) + population(x, c, d);
#else
        dst[i] = hits(x, a) + hits(x, b) + hits(x, c) + hits(x, d);
#endif
    }
#elif defined(QUERIES)
    size_t i = 0;
    for (; i + 64 <= n; i += 64) {
        __m512 x[4];
        __m512i counts[4];
        for (unsigned t = 0; t < 4; ++t) {
            x[t] = _mm512_loadu_ps(src + i + 16 * t);
            counts[t] = _mm512_setzero_si512();
        }
        for (unsigned j = 0; j < 64; ++j) {
            __m512 y = _mm512_set1_ps(src[j]);
            for (unsigned t = 0; t < 4; ++t)
                counts[t] = update(counts[t], x[t], y);
        }
        for (unsigned t = 0; t < 4; ++t)
            _mm512_storeu_si512(dst + i + 16 * t, counts[t]);
    }
    for (; i < n; i += 16) {
        __mmask16 live = (n - i >= 16) ? 0xffff : (__mmask16)((1u << (n - i)) - 1);
        __m512 x = _mm512_maskz_loadu_ps(live, src + i);
        __m512i v = _mm512_setzero_si512();
        for (unsigned j = 0; j < 64; ++j)
            v = update(v, x, _mm512_set1_ps(src[j]));
        _mm512_mask_storeu_epi32(dst + i, live, v);
    }
#elif defined(KEYS)
    __m512i cuts[8];
    for (int j = 0; j < 4; ++j)
        asif_directed_cuts(_mm512_loadu_ps(src + 16 * j), &cuts[j], &cuts[j + 4]);
    for (size_t i = 0; i < n; ++i) {
        __m512i key = _mm512_set1_epi32((int)asif_query_key(src[i]));
        uint32_t sum = 0;
#pragma clang loop unroll(full)
        for (int j = 0; j < 8; ++j)
            sum += __builtin_popcount(_mm512_cmpgt_epu32_mask(key, cuts[j]));
        dst[i] = sum;
    }
#elif defined(SEARCH)
    uint32_t cut[128];
    asif_directed_prepare(src, cut);
    size_t i = 0;
    for (; i + 16 <= n; i += 16) {
        __m512i k = asif_keys16(_mm512_loadu_ps(src + i));
        _mm512_storeu_si512(dst + i, gather_rank(k, cut));
    }
    if (i < n) {
        __mmask16 live = (__mmask16)((1u << (n - i)) - 1);
        __m512i k = asif_keys16(_mm512_maskz_loadu_ps(live, src + i));
        _mm512_mask_storeu_epi32(dst + i, live, gather_rank(k, cut));
    }
#elif defined(PERMUTE) || defined(NETWORK) || defined(ORDERED)
    uint32_t heap[128];
#if defined(PERMUTE)
    asif_shifted_heap(src, heap);
#elif defined(NETWORK)
    asif_network_heap(src, heap, 0);
#else
    asif_network_heap(src, heap, 1);
#endif
    asif_heap_count(src, heap, dst, n);
#elif defined(SHUFFLED) || defined(PIVOTS) || defined(UPPER)
    uint32_t heap[128];
#ifdef PIVOTS
    const int floating = 1;
#else
    const int floating = 0;
#endif
#ifdef UPPER
    const int upper = 1;
#else
    const int upper = 0;
#endif
    asif_shuffled_heap(src, heap, floating);
    asif_count_mode(src, heap, dst, n, floating, upper);
#elif defined(REUSE)
    asif_heap_count(src, prepared, dst, n);
#else
#error "Select one arm"
#endif
}
