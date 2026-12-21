/* AVX-512F, BW, DQ and VNNI. Nearest-even, nontrapping, value bits only.
 * See ../nvfp4.h for input, packing, lifetime and output contracts. */
#ifndef ASIF_X86_NVFP4_H
#define ASIF_X86_NVFP4_H
#include "../nvfp4.h"
#include <immintrin.h>
#include <string.h>

typedef enum { ASIF_NV_AUTO, ASIF_NV_NARROW, ASIF_NV_SPLIT, ASIF_NV_WIDE } AsIfNVPath;

/* (packed & 15) xor sign. The mask removes contamination from the
 * adjacent byte after a word shift. Entries 0 and 8 both decode to 0. */
static inline __m512i asif_nv_four(__m512i sum, __m512i raw, uint32_t sign, uint32_t mag) {
    const __m128i table = _mm_setr_epi8(0, 1, 2, 3, 4, 6, 8, 12, 0, -1, -2, -3, -4, -6, -8, -12);
    __m512i index = _mm512_ternarylogic_epi32(raw, _mm512_set1_epi32(0x0f0f0f0f),
                                              _mm512_set1_epi32((int)sign), 0x6a);
    __m512i weight = _mm512_shuffle_epi8(_mm512_broadcast_i32x4(table), index);
    return _mm512_dpbusd_epi32(sum, _mm512_set1_epi32((int)mag), weight);
}

static inline __m512i asif_nv_coeff(const uint8_t *codes, const uint8_t *scales,
                                    const AsIfNVGroup *x, __m512i *exponent) {
    __m512i lo = _mm512_loadu_si512(codes), hi = _mm512_loadu_si512(codes + 64);
    __m512i s = _mm512_cvtepu8_epi32(_mm_loadu_si128((const __m128i_u *)scales));
    *exponent = _mm512_add_epi32(_mm512_srli_epi32(s, 4), _mm512_set1_epi32((int)x->shift));
    __m512i c = asif_nv_four(_mm512_setzero_si512(), lo, x->sign[0], x->mag[0]);
    c = asif_nv_four(c, _mm512_srli_epi16(lo, 4), x->sign[1], x->mag[1]);
    c = asif_nv_four(c, hi, x->sign[2], x->mag[2]);
    c = asif_nv_four(c, _mm512_srli_epi16(hi, 4), x->sign[3], x->mag[3]);
    return _mm512_mullo_epi32(c, _mm512_and_si512(s, _mm512_set1_epi32(15)));
}

static inline __m512i asif_nv_join(__m256i low, __m256i high) {
    return _mm512_add_epi64(_mm512_cvtepu32_epi64(low),
                            _mm512_slli_epi64(_mm512_cvtepi32_epi64(high), 24));
}

static inline __m512i asif_nv_shift8(__m256i c, __m256i e) {
    return _mm512_sllv_epi64(_mm512_cvtepi32_epi64(c), _mm512_cvtepu32_epi64(e));
}

static inline __m256i asif_nv_upper(__m512i v) {
    return _mm512_extracti64x4_epi64(v, 1);
}

/* Call with a constant path. A NULL count pointer allows the optimizer
 * to omit all intermediate exports in the normal binary32 entry point. */
static inline __attribute__((always_inline)) void asif_nv_rows(const AsIfNVMatrix *w,
                                                               const AsIfNVVector *x, float *out,
                                                               int64_t *counts, AsIfNVPath path) {
    int drop = path == ASIF_NV_NARROW ? (int)(w->drop + x->drop) : 0;
    uint32_t bits = (uint32_t)(127 - 20 + drop) << 23;
    float factor;
    memcpy(&factor, &bits, sizeof factor);
    const uint8_t *tile = w->packed;
    for (size_t i = 0; i < w->rows; i += 16, tile += 144 * w->blocks) {
        const uint8_t *scales = tile + 128 * w->blocks;
        __m512i a = _mm512_setzero_si512(), b = a;
        for (unsigned j = 0; j < w->blocks; ++j) {
            __m512i e;
            __m512i c = asif_nv_coeff(tile + 128 * j, scales + 16 * j, &x->group[j], &e);
            if (path == ASIF_NV_NARROW) {
                /* A zero scale can give a negative shift. VPSLLVD
                 * returns zero in this case, and c is already zero. */
                e = _mm512_sub_epi32(e, _mm512_set1_epi32(drop));
                a = _mm512_add_epi32(a, _mm512_sllv_epi32(c, e));
            } else if (path == ASIF_NV_SPLIT) {
                /* Euclidean base-2^24 digits of c*2^e. The low sum is
                 * unsigned. Keep its carries through bit 31 at join. */
                __m512i low =
                    _mm512_and_si512(_mm512_sllv_epi32(c, e), _mm512_set1_epi32(0xffffff));
                __m512i high = _mm512_srav_epi32(_mm512_slli_epi32(c, 4),
                                                 _mm512_sub_epi32(_mm512_set1_epi32(28), e));
                a = _mm512_add_epi32(a, low);
                b = _mm512_add_epi32(b, high);
            } else {
                a = _mm512_add_epi64(
                    a, asif_nv_shift8(_mm512_castsi512_si256(c), _mm512_castsi512_si256(e)));
                b = _mm512_add_epi64(b, asif_nv_shift8(asif_nv_upper(c), asif_nv_upper(e)));
            }
        }

        __m512 value;
        if (path == ASIF_NV_NARROW) {
            value = _mm512_cvtepi32_ps(a);
            if (counts) {
                __m256i shifts = _mm256_set1_epi32(drop);
                b = asif_nv_shift8(asif_nv_upper(a), shifts);
                a = asif_nv_shift8(_mm512_castsi512_si256(a), shifts);
            }
        } else {
            if (path == ASIF_NV_SPLIT) {
                __m512i upper = asif_nv_join(asif_nv_upper(a), asif_nv_upper(b));
                a = asif_nv_join(_mm512_castsi512_si256(a), _mm512_castsi512_si256(b));
                b = upper;
            }
            value = _mm512_insertf32x8(_mm512_castps256_ps512(_mm512_cvtepi64_ps(a)),
                                       _mm512_cvtepi64_ps(b), 1);
        }
        if (counts) {
            _mm512_storeu_si512(counts + i, a);
            _mm512_storeu_si512(counts + i + 8, b);
        }
        _mm512_storeu_ps(out + i, _mm512_mul_ps(value, _mm512_set1_ps(factor)));
    }
}

/* Return zero without writing a result if packing failed, lengths do
 * not agree or a requested narrow reduction does not meet its bound.
 * counts is optional and, when supplied, must have room for n words. */
static inline int asif_nv_matvec(const AsIfNVMatrix *w, const AsIfNVVector *x, float *out,
                                 int64_t *counts, size_t n, AsIfNVPath path) {
    if (!out || !w->packed || !x->blocks || w->blocks != x->blocks || w->rows != n)
        return 0;
    if (path == ASIF_NV_AUTO)
        path = asif_nv_narrow(w, x) ? ASIF_NV_NARROW : ASIF_NV_SPLIT;
    switch (path) {
    case ASIF_NV_NARROW:
        if (!asif_nv_narrow(w, x))
            return 0;
        asif_nv_rows(w, x, out, counts, ASIF_NV_NARROW);
        break;
    case ASIF_NV_SPLIT:
        asif_nv_rows(w, x, out, counts, ASIF_NV_SPLIT);
        break;
    case ASIF_NV_WIDE:
        asif_nv_rows(w, x, out, counts, ASIF_NV_WIDE);
        break;
    default:
        return 0;
    }
    return 1;
}
#endif
