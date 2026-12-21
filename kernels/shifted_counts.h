#ifndef AS_IF_SHIFTED_COUNTS_H
#define AS_IF_SHIFTED_COUNTS_H

// Count [RN32(x-y)>c] over 64 fixed y and two cutoffs c. Only the total
// count is visible. RN-even with gradual underflow, unconstrained NaN
// payloads, unobserved flags and no fast-math reassociation. The two
// cutoff words are those of explog_gpu_asif.spvasm. No exp/log evaluation
// is part of this header's contract.
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define ASIF_EXP_CUT (-0x1.62e42ep-1f)
#define ASIF_LOG_CUT 0x1.78b564p-2f

static inline uint32_t asif_count_bits(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof u);
    return u;
}

// Input word must be ordered. The two zeros have the same key. Adjacent
// distinct numbers including infinities differ by one in the key.
static inline uint32_t asif_count_ordered(uint32_t u) {
    return u >> 31 ? 0u - u : (u ^ UINT32_C(0x80000000));
}

static inline uint32_t asif_query_key(float x) {
    uint32_t u = asif_count_bits(x);
    return (u & 0x7fffffffu) > 0x7f800000u ? 0u : asif_count_ordered(u);
}

// m is the exact midpoint of c and its successor. t=RN32(y+m) is
// either the last failing input or its successor. Testing t with the
// original rounded subtraction resolves which one, including ties.
static inline void asif_pair_cuts(float y, uint32_t *exp, uint32_t *log) {
    uint32_t u = asif_count_bits(y);
    if ((u & 0x7fffffffu) >= 0x7f800000u) {
        *exp = *log = u == 0xff800000u ? 0x00800000u : 0xff800000u;
        return;
    }
    // Odd 25-bit midpoint numerators 23258157 = 3*7752719 and
    // 24687973 = 19*1299367. Rounding either product alone is wrong.
    float a = fmaf(-3.0f, 0x1.d9303cp-3f, y);
    float b = fmaf(19.0f, 0x1.3d3a7p-6f, y);
    *exp = asif_count_ordered(asif_count_bits(a)) - (a - y > ASIF_EXP_CUT);
    *log = asif_count_ordered(asif_count_bits(b)) - (b - y > ASIF_LOG_CUT);
}

static inline int asif_cut_order(const void *l, const void *r) {
    uint32_t a = *(const uint32_t *)l, b = *(const uint32_t *)r;
    return (a > b) - (a < b);
}

static inline void asif_count_prepare(const float *y, uint32_t *cuts) {
    for (unsigned j = 0; j < 64; ++j)
        asif_pair_cuts(y[j], cuts + j, cuts + 64 + j);
    qsort(cuts, 128, sizeof(*cuts), asif_cut_order);
}

// Fixed-depth lower_bound with no sentinels. Before a step, index is
// a multiple of twice the step, so the last probe is at most 127.
static inline uint32_t asif_count_rank(uint32_t k, const uint32_t *cuts) {
    uint32_t i = 0;
    for (unsigned step = 64; step; step >>= 1) {
        unsigned j = i + step;
        i = k > cuts[j] ? j : i;
    }
    return i + (k > cuts[0]);
}

static inline void asif_count_rows(const float *restrict x, const uint32_t *restrict cuts,
                                   uint32_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; ++i)
        out[i] = asif_count_rank(asif_query_key(x[i]), cuts);
}

#if defined(__AVX512F__)
#include <immintrin.h>

static inline __m512i asif_ordered16(__m512i u) {
    __m512i sign = _mm512_set1_epi32(INT32_MIN);
    return _mm512_mask_sub_epi32(_mm512_xor_si512(u, sign),
                                 _mm512_cmp_epi32_mask(u, _mm512_setzero_si512(), _MM_CMPINT_LT),
                                 _mm512_setzero_si512(), u);
}

// Odd c ties pass (upward with >=), even c ties fail (downward with >).
// Use ordered integer cut keys so that the two counts can be merged.
static inline void asif_directed_cuts(__m512 y, __m512i *exp, __m512i *log) {
    const __m512 a = _mm512_fmadd_round_ps(_mm512_set1_ps(-3.0f), _mm512_set1_ps(0x1.d9303cp-3f), y,
                                           _MM_FROUND_TO_POS_INF | _MM_FROUND_NO_EXC);
    const __m512 b = _mm512_fmadd_round_ps(_mm512_set1_ps(19.0f), _mm512_set1_ps(0x1.3d3a7p-6f), y,
                                           _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC);
    const __m512i w = _mm512_castps_si512(y);
    __mmask16 special =
        _mm512_cmpge_epu32_mask(_mm512_slli_epi32(w, 1), _mm512_set1_epi32(-16777216));
    __mmask16 neginf = _mm512_cmpeq_epi32_mask(w, _mm512_set1_epi32(-8388608));
    __m512i edge =
        _mm512_mask_mov_epi32(_mm512_set1_epi32(-8388608), neginf, _mm512_set1_epi32(0x00800000));
    *exp = _mm512_mask_mov_epi32(
        _mm512_sub_epi32(asif_ordered16(_mm512_castps_si512(a)), _mm512_set1_epi32(1)), special,
        edge);
    *log = _mm512_mask_mov_epi32(asif_ordered16(_mm512_castps_si512(b)), special, edge);
}

static inline void asif_directed_prepare(const float *y, uint32_t *cuts) {
    for (unsigned j = 0; j < 64; j += 16) {
        __m512i a, b;
        asif_directed_cuts(_mm512_loadu_ps(y + j), &a, &b);
        _mm512_storeu_si512(cuts + j, a);
        _mm512_storeu_si512(cuts + j + 64, b);
    }
    qsort(cuts, 128, sizeof(*cuts), asif_cut_order);
}
#endif

#endif
