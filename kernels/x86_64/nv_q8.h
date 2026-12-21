/* AVX-512F, BW and VNNI. Little endian, RNE, nontrapping.
 * Value bits of each row dot before an optional final rescale. */
#ifndef ASIF_X86_NV_Q8_H
#define ASIF_X86_NV_Q8_H
#include "../nv_q8.h"
#include <immintrin.h>

static inline __m512i asif_nv_bias_dot(__m512i a, __m512i w, int32_t x) {
    const __m128i table = _mm_setr_epi8(12, 13, 14, 15, 16, 18, 20, 24, 12, 11, 10, 9, 8, 6, 4, 0);
    __m512i ids = _mm512_and_si512(w, _mm512_set1_epi32(0x0f0f0f0f));
    __m512i u = _mm512_shuffle_epi8(_mm512_broadcast_i32x4(table), ids);
    return _mm512_dpbusd_epi32(a, u, _mm512_set1_epi32(x));
}

static inline __m512 asif_nv_q8_scale(const uint8_t *tag, float lifted) {
    __m512i s = _mm512_cvtepu8_epi32(_mm_loadu_si128((const __m128i_u *)tag));
    return _mm512_mul_ps(_mm512_castsi512_ps(_mm512_slli_epi32(s, 20)), _mm512_set1_ps(lifted));
}

static inline __attribute__((always_inline)) void
asif_nv_q8_rows(const AsIfNVQ8Matrix *w, const AsIfNVQ8Vector *x, float *out, AsIfNVOrder order,
                __m512 (*scale)(const uint8_t *, float)) {
    const uint8_t *p = w->packed;
    for (size_t i = 0; i < w->rows; i += 16) {
        __m512 sum[8];
        for (int k = 0; k < 8; k++)
            sum[k] = _mm512_setzero_ps();
        for (unsigned b = 0; b < w->blocks; b += 4) {
#pragma GCC unroll 4
            for (unsigned j = 0; j < 4; ++j, p += 144) {
                const AsIfNVQ8Group *g = &x->group[b + j];
                __m512 factor = scale(p + 128, g->lifted);
                __m512i lo = _mm512_loadu_si512(p);
                __m512i hi = _mm512_loadu_si512(p + 64);
                __m512i v[4] = {lo, hi, _mm512_srli_epi16(lo, 4), _mm512_srli_epi16(hi, 4)};
                if (order == ASIF_NV_ARM4) {
                    __m512i a = _mm512_set1_epi32(g->total);
                    for (int k = 0; k < 4; k++)
                        a = asif_nv_bias_dot(a, v[k], g->raw[k]);
                    sum[j] = _mm512_fmadd_ps(_mm512_cvtepi32_ps(a), factor, sum[j]);
                } else {
                    for (int k = 0; k < 4; k++) {
                        int lane = (int)(j % 2) * 4 + k;
                        __m512i a =
                            asif_nv_bias_dot(_mm512_set1_epi32(g->bias[k]), v[k], g->raw[k]);
                        sum[lane] = _mm512_fmadd_ps(_mm512_cvtepi32_ps(a), factor, sum[lane]);
                    }
                }
            }
        }
        __m512 a, b;
        if (order == ASIF_NV_ARM4) {
            a = _mm512_add_ps(sum[0], sum[1]);
            b = _mm512_add_ps(sum[2], sum[3]);
        } else {
            for (int k = 0; k < 4; k++)
                sum[k] = _mm512_add_ps(sum[k], sum[k + 4]);
            a = _mm512_add_ps(sum[0], sum[2]);
            b = _mm512_add_ps(sum[1], sum[3]);
        }
        _mm512_storeu_ps(out + i, _mm512_add_ps(a, b));
    }
}

static inline int asif_nv_q8_matvec(const AsIfNVQ8Matrix *w, const AsIfNVQ8Vector *x, float *out,
                                    size_t n, AsIfNVOrder order) {
    if (!out || !w->packed || !x->blocks || w->blocks != x->blocks || w->rows != n)
        return 0;
    if (order == ASIF_NV_ARM4)
        asif_nv_q8_rows(w, x, out, ASIF_NV_ARM4, asif_nv_q8_scale);
    else if (order == ASIF_NV_X86_8)
        asif_nv_q8_rows(w, x, out, ASIF_NV_X86_8, asif_nv_q8_scale);
    else
        return 0;
    return 1;
}

#endif
