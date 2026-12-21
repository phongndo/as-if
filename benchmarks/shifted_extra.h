/* Controls for shifted-plan.md, using the original rounded subtraction
 * and ordered FP comparisons. Fast-math flags are off in every arm. */
#if defined(PACKMASK)
static inline __mmask32 pair_masks(__m512 x, __m512 y) {
    __m512 v = _mm512_sub_ps(x, y);
    __mmask16 e = _mm512_cmp_ps_mask(v, _mm512_set1_ps(ASIF_EXP_CUT), _CMP_GT_OQ);
    __mmask16 l = _mm512_cmp_ps_mask(v, _mm512_set1_ps(ASIF_LOG_CUT), _CMP_GT_OQ);
    return _mm512_kunpackw(e, l);
}
static inline unsigned population(__m512 x, __m512 a, __m512 b) {
    return __builtin_popcountll(_mm512_kunpackd(pair_masks(x, a), pair_masks(x, b)));
}
#endif

#if defined(TWOHEAP) || defined(DIRECT)
/* Same input order as the transformed search. Directly evaluate
 * RN32(x - probe) > c at internal nodes with original float words. */
static inline void direct_heap(const float *y, float *h) {
    __m512i sorted[4];
    for (unsigned i = 0; i < 4; ++i)
        sorted[i] = asif_offset_keys(_mm512_loadu_ps(y + 16 * i));
    asif_sort64(sorted);
#if defined(DIRECT)
    for (unsigned i = 0; i < 4; ++i)
        sorted[i] = _mm512_castps_si512(asif_offset_values(sorted[i]));
    asif_shuffle_levels(sorted, 2, h);
#else
    float ordered[64];
    for (unsigned i = 0; i < 4; ++i)
        _mm512_storeu_ps(ordered + 16 * i, asif_offset_values(sorted[i]));
    h[0] = ordered[0];
    for (unsigned width = 1; width < 64; width *= 2)
        for (unsigned lane = 0; lane < width; ++lane)
            h[width + lane] = ordered[(lane * 2 + 1) * (32 / width)];
#endif
}

static inline __mmask16 passes(__m512 x, __m512 y, __m512 c) {
    return _mm512_cmp_ps_mask(_mm512_sub_ps(x, y), c, _CMP_GT_OQ);
}
static inline __m512i probe(__m512i i, __m512 x, __m512 y, __m512 c) {
    __m512i base = _mm512_add_epi32(i, i);
    return _mm512_mask_add_epi32(base, passes(x, y, c), base, _mm512_set1_epi32(1));
}
static inline __m512i direct_rank(__m512 x, const float *h, __m512 c) {
    __m512 top = _mm512_loadu_ps(h);
    __m512i one = _mm512_set1_epi32(1);
    __m512i i = probe(one, x, _mm512_set1_ps(h[1]), c);
    i = probe(i, x, _mm512_permutexvar_ps(i, top), c);
    i = probe(i, x, _mm512_permutexvar_ps(i, top), c);
    i = probe(i, x, _mm512_permutexvar_ps(i, top), c);
    i = probe(i, x, _mm512_permutexvar_ps(i, _mm512_loadu_ps(h + 16)), c);
    i = probe(i, x, _mm512_permutex2var_ps(_mm512_loadu_ps(h + 32), i, _mm512_loadu_ps(h + 48)), c);
    i = _mm512_sub_epi32(i, _mm512_set1_epi32(64));
    return _mm512_mask_add_epi32(i, passes(x, _mm512_set1_ps(h[0]), c), i, one);
}
static inline __m512i double_rank(__m512 x, const float *h) {
    return _mm512_add_epi32(direct_rank(x, h, _mm512_set1_ps(ASIF_EXP_CUT)),
                            direct_rank(x, h, _mm512_set1_ps(ASIF_LOG_CUT)));
}
#endif
