/* AVX-512 VNNI projection for complete panels of 16 rows.
 * Build with -fno-fast-math -ffp-contract=off. Use binary32 nearest-even
 * with gradual underflow. The outputs are score words, excluding FP flags. */
#ifndef AS_IF_Q4_COLUMNS_H
#define AS_IF_Q4_COLUMNS_H

#include "llm_quantdot.h"
#include <stdlib.h>

#if defined(__x86_64__) && defined(__AVX512VNNI__)
#pragma STDC FP_CONTRACT OFF

/* qs[g][r] holds bytes 4g..4g+3 of row r. A broadcast of four Q8
 * bytes therefore updates one complete four-term partial sum per lane.
 * Low nibbles pair with activations 0..15 and high with 16..31. */
typedef struct {
    _Alignas(64) uint8_t qs[4][16][4];
    float scales[16];
} AsIfQ4ColumnBlock;
_Static_assert(sizeof(AsIfQ4ColumnBlock) == 16 * sizeof(AsIfQ4Block),
               "column packing must preserve the row-major byte count");

typedef struct {
    AsIfQ4ColumnBlock *panels;
    size_t M, nb;
    int fma_safe;
} AsIfQ4Columns;

static inline void asif_q4_columns_free(AsIfQ4Columns *p) {
    if (p) {
        free(p->panels);
        *p = (AsIfQ4Columns){0};
    }
}

static inline uint32_t asif_q4_columns_bits(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof(u));
    return u;
}

/* W[M][nb] is copied into out, which must be fresh or already freed.
 * Keep the packed data immutable. Every SmolLM projection has M % 16 == 0. */
static inline int asif_q4_columns_pack(const AsIfQ4Block *W, size_t M, size_t nb,
                                      AsIfQ4Columns *out) {
    if (!out) return -1;
    *out = (AsIfQ4Columns){0};
    if (!W || !M || (M & 15u) || !nb || M > SIZE_MAX / sizeof(*W) / nb) return -1;
    AsIfQ4ColumnBlock *panels = aligned_alloc(64, M / 16 * nb * sizeof(*panels));
    if (!panels) return -1;

    int safe = 1;
    for (size_t p = 0; p < M / 16; ++p) {
        for (size_t b = 0; b < nb; ++b) {
            AsIfQ4ColumnBlock *dst = panels + p * nb + b;
            for (size_t r = 0; r < 16; ++r) {
                const AsIfQ4Block *src = W + (16 * p + r) * nb + b;
                for (int g = 0; g < 4; ++g)
                    memcpy(dst->qs[g][r], src->qs + 4 * g, 4);
                dst->scales[r] = src->scale;
                uint32_t u = asif_q4_columns_bits(src->scale);
                safe &= !(u & 0xffffu) && (u & 0x7fffffffu) < 0x40000000u;
            }
        }
    }
    *out = (AsIfQ4Columns){panels, M, nb, safe};
    return 0;
}

/* Either signed zero or a positive power of two through 2^112, including
 * powers smaller than the smallest normal. Scan once per row range. */
static inline int asif_q4_columns_scales_ok(const AsIfQ8Block *x, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        uint32_t u = asif_q4_columns_bits(x[i].scale);
        if (u <= 0x77800000u && !(u & 0x007fffffu)) continue;
        if (u == 0x80000000u || (u < 0x00800000u && !(u & (u - 1u)))) continue;
        return 0;
    }
    return 1;
}

static inline __m512i asif_q4_columns_broadcast(const int8_t *q) {
    int32_t word;
    memcpy(&word, q, sizeof(word));
    return _mm512_set1_epi32(word);
}

/* Force T and fused to specialize outside the block recurrence. Eight
 * tokens reuse the eight unpacked weight vectors and leave registers
 * for independent dot chains. Each activation's sum_q must be the exact
 * sum of its 32 signed bytes, as in asif_e8m0_quantize_q8. */
#define ASIF_COLUMNS_INLINE static inline __attribute__((always_inline))
ASIF_COLUMNS_INLINE void asif_q4_columns_tile(const AsIfQ4ColumnBlock *restrict panel,
                                              const AsIfQ8Block *restrict X,
                                              float *restrict Y, size_t nb, size_t M,
                                              int T, int fused) {
    const __m512i mask = _mm512_set1_epi8(15);
    __m512 acc[8];
    for (int t = 0; t < T; ++t) acc[t] = _mm512_setzero_ps();
    for (size_t b = 0; b < nb; ++b) {
        __m512i lo[4], hi[4];
        for (int g = 0; g < 4; ++g) {
            __m512i u = _mm512_load_si512(panel[b].qs[g]);
            lo[g] = _mm512_and_si512(u, mask);
            hi[g] = _mm512_and_si512(_mm512_srli_epi32(u, 4), mask);
        }
        __m512 sw = _mm512_load_ps(panel[b].scales);
#if defined(__clang__)
#pragma clang loop unroll(full)
#elif defined(__GNUC__)
#pragma GCC unroll 8
#endif
        for (int t = 0; t < T; ++t) {
            const AsIfQ8Block *x = X + t * nb + b;
            __m512i lo0 = _mm512_set1_epi32(-8 * x->sum_q);
            __m512i hi0 = _mm512_setzero_si512();
            __m512i lo1 = _mm512_setzero_si512();
            __m512i hi1 = _mm512_setzero_si512();
            for (int g = 0; g < 4; ++g) {
                __m512i xl = asif_q4_columns_broadcast(x->qs + 4 * g);
                __m512i xh = asif_q4_columns_broadcast(x->qs + 16 + 4 * g);
                if (T <= 2 && g >= 2) {
                    lo1 = _mm512_dpbusd_epi32(lo1, lo[g], xl);
                    hi1 = _mm512_dpbusd_epi32(hi1, hi[g], xh);
                } else {
                    lo0 = _mm512_dpbusd_epi32(lo0, lo[g], xl);
                    hi0 = _mm512_dpbusd_epi32(hi0, hi[g], xh);
                }
            }
            __m512i dot = _mm512_add_epi32(lo0, hi0);
            if (T <= 2) dot = _mm512_add_epi32(dot, _mm512_add_epi32(lo1, hi1));
            __m512 z = _mm512_cvtepi32_ps(dot);
            __m512 s = _mm512_mul_ps(sw, _mm512_set1_ps(x->scale));
            /* Keep the rounding of sw*sx, including underflow. Guarded sw
             * is BF16 with |sw| < 2. Power-of-two scaling and rounding to
             * subnormal precision leave at most eight significant bits in s.
             * |dot| <= 32*8*128. The product has coefficient at most
             * 255*32768 < 2^23 and magnitude < 2^113 * 2^15. It remains
             * a multiple of 2^-149, so s*dot is exactly representable. */
            acc[t] = fused ? _mm512_fmadd_ps(s, z, acc[t])
                           : _mm512_add_ps(acc[t], _mm512_mul_ps(s, z));
        }
    }
    for (int t = 0; t < T; ++t) _mm512_storeu_ps(Y + t * M, acc[t]);
}

ASIF_COLUMNS_INLINE void asif_q4_columns_run(const AsIfQ4Columns *p,
                                             const AsIfQ8Block *X, float *Y,
                                             size_t B, size_t r0, size_t r1, int fused) {
    size_t nb = p->nb, M = p->M;
    if (B == 1) {
        for (size_t r = r0; r < r1; r += 16)
            asif_q4_columns_tile(p->panels + (r / 16) * nb, X, Y + r, nb, M, 1, fused);
        return;
    }
    for (size_t r = r0; r < r1; r += 16) {
        const AsIfQ4ColumnBlock *panel = p->panels + (r / 16) * nb;
        size_t t = 0;
        for (; t + 8 <= B; t += 8)
            asif_q4_columns_tile(panel, X + t * nb, Y + t * M + r, nb, M, 8, fused);
        if (B & 4) {
            asif_q4_columns_tile(panel, X + t * nb, Y + t * M + r, nb, M, 4, fused);
            t += 4;
        }
        if (B & 2) {
            asif_q4_columns_tile(panel, X + t * nb, Y + t * M + r, nb, M, 2, fused);
            t += 2;
        }
        if (B & 1)
            asif_q4_columns_tile(panel, X + t * nb, Y + t * M + r, nb, M, 1, fused);
    }
}
#undef ASIF_COLUMNS_INLINE

/* X[B][nb] and Y[B][M] must be disjoint from each other and the packed
 * storage. Write only columns [r0,r1) of each output token. With allow_fma
 * nonzero, fuse the update only if both scale checks pass. Return -1 for
 * invalid dimensions or pointers, zero for either successful arithmetic path. */
static inline int asif_q4_columns_range(const AsIfQ4Columns *p, const AsIfQ8Block *X,
                                        float *Y, size_t B, size_t r0, size_t r1,
                                        int allow_fma) {
    size_t n, scores;
    if (!p || !p->panels || !X || !Y || !B || !p->M || !p->nb ||
        ((r0 | r1) & 15u) || r0 > r1 || r1 > p->M ||
        __builtin_mul_overflow(B, p->nb, &n) || n > SIZE_MAX / sizeof(*X) ||
        __builtin_mul_overflow(B, p->M, &scores) || scores > SIZE_MAX / sizeof(*Y))
        return -1;
    if (r0 == r1) return 0;
    if (allow_fma && p->fma_safe && asif_q4_columns_scales_ok(X, n))
        asif_q4_columns_run(p, X, Y, B, r0, r1, 1);
    else
        asif_q4_columns_run(p, X, Y, B, r0, r1, 0);
    return 0;
}
#endif
#endif
