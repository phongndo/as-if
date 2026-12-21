/* Raw NVFP4 × Q8_0 in the x86 eight-lane order. Same ISA, byte
 * ranges, shape, aliasing and FP contract as nv_q8_direct.h. F16C
 * must widen even subnormal binary16 inputs. No FP flag guarantee.
 * See AsIf.X86.PinDelayed for the arithmetic after integer decoding. */
#ifndef ASIF_X86_NV_Q8_SCALE_H
#define ASIF_X86_NV_Q8_SCALE_H
#include "nv_q8_direct.h"

typedef struct {
    __m512i x, bias;
    __m128 d;
} AsIfNVScaleBlock;

/* First four bytes are readable. Overwrite bytes 2 and 3 (Q8 data)
 * before conversion. Bits 32..63 are zero, independent of the FMA
 * accumulator. Produce [d0,d0,d1,d1] with one F16C conversion. */
static inline __m128 asif_nv_scale_pair(const uint8_t *x) {
    int16_t b;
    memcpy(&b, x + 34, 2);
    __m128i pair = _mm_insert_epi16(_mm_loadu_si32(x), b, 1);
    __m128 d = _mm_cvtph_ps(pair);
    return _mm_unpacklo_ps(d, d);
}

static inline AsIfNVScaleBlock asif_nv_scale_input(const uint8_t *x, int late) {
    __m256i lo = _mm256_loadu_si256((const __m256i_u *)(x + 2));
    __m256i hi = _mm256_loadu_si256((const __m256i_u *)(x + 36));
    __m512i a = _mm512_inserti64x4(_mm512_castsi256_si512(lo), hi, 1);
    __m512i z = _mm512_setzero_si512();
    __m512i bias = _mm512_sub_epi32(z, _mm512_dpbusd_epi32(z, _mm512_set1_epi8(12), a));
    __m128 d = asif_nv_scale_pair(x);
    return (AsIfNVScaleBlock){a, bias, late ? d : _mm_mul_ps(d, _mm_set1_ps(0x1p7f))};
}

/* Read the first eight bytes of the 36-byte weight record. Only the
 * four unsigned E4M3FN scales enter the half-to-float conversion.
 * Shifting each scale left seven yields exactly scale/256 as binary16.
 * The integer codes are twice E2M1, leaving a factor of 128 to restore. */
static inline __m512 asif_nv_scale_expand(const uint8_t *w, __m128 d) {
    __m128i h = _mm_cvtepu8_epi16(_mm_loadl_epi64((const __m128i_u *)w));
    __m128 f = _mm_cvtph_ps(_mm_slli_epi16(h, 7));
    __m128 ab = _mm_mul_ps(f, d);
    const __m512i which = _mm512_setr_epi32(0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3);
    return _mm512_permutexvar_ps(which, _mm512_castps128_ps512(ab));
}

/* Interleave each eight low nibbles with their eight high partners in
 * one permutation. Indices 4..7 and 12..15 are never read, so both
 * 256-to-512 casts can leave the upper half unspecified. As in the
 * original direct decoder, only the low four bits of each byte matter. */
static inline __m512i asif_nv_interleave(const uint8_t *w) {
    const __m128i lut = _mm_setr_epi8(12, 13, 14, 15, 16, 18, 20, 24, 12, 11, 10, 9, 8, 6, 4, 0);
    __m256i lo = _mm256_loadu_si256((const __m256i_u *)(w + 4));
    __m256i hi = _mm256_srli_epi16(lo, 4);
    __m512i positions = _mm512_setr_epi64(0, 8, 1, 9, 2, 10, 3, 11);
    __m512i ids = _mm512_permutex2var_epi64(_mm512_castsi256_si512(lo), positions,
                                            _mm512_castsi256_si512(hi));
    return _mm512_permutexvar_epi8(ids, _mm512_broadcast_i32x4(lut));
}

static inline __m256 asif_nv_scale_apply(__m256 sum, __m512i codes, AsIfNVScaleBlock x, __m512 scale) {
    __m512i dot = _mm512_dpbusd_epi32(x.bias, codes, x.x);
    __m512 value = _mm512_cvtepi32_ps(dot);
    sum = _mm256_fmadd_ps(_mm512_castps512_ps256(value), _mm512_castps512_ps256(scale), sum);
    return _mm256_fmadd_ps(_mm512_extractf32x8_ps(value, 1), _mm512_extractf32x8_ps(scale, 1), sum);
}

static inline __m256 asif_nv_scale_step(__m256 sum, const uint8_t *w, AsIfNVScaleBlock x,
                                          int interleave) {
    __m512i codes = interleave ? asif_nv_interleave(w) : asif_nv_direct_weight(w);
    return asif_nv_scale_apply(sum, codes, x, asif_nv_scale_expand(w, x.d));
}

static inline int32_t asif_nv_scale_bytes(const uint8_t *w) {
    int32_t bits;
    memcpy(&bits, w, 4);
    return bits;
}

/* One conversion for all 16 weight scales in four rows. Expand each
 * scale only after multiplying it by its paired activation scale. */
static inline void asif_nv_scale_four(__m256 *v, const uint8_t *w, size_t stride, AsIfNVScaleBlock x) {
    __m128i raw = _mm_loadu_si32(w);
    raw = _mm_insert_epi32(raw, asif_nv_scale_bytes(w + stride), 1);
    raw = _mm_insert_epi32(raw, asif_nv_scale_bytes(w + 2 * stride), 2);
    raw = _mm_insert_epi32(raw, asif_nv_scale_bytes(w + 3 * stride), 3);
    __m256i halves = _mm256_slli_epi16(_mm256_cvtepu8_epi16(raw), 7);
    __m512 p = _mm512_mul_ps(_mm512_cvtph_ps(halves), _mm512_broadcast_f32x4(x.d));
    const __m512i lane = _mm512_setr_epi32(0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3);
#pragma GCC unroll 4
    for (int k = 0; k < 4; ++k) {
        __m512i which = _mm512_add_epi32(lane, _mm512_set1_epi32(4 * k));
        __m512 factor = _mm512_permutexvar_ps(which, p);
        v[k] = asif_nv_scale_apply(v[k], asif_nv_interleave(w + k * stride), x, factor);
    }
}

static inline float asif_nv_scale_row(int n, const uint8_t *w, const uint8_t *x, int nrc, int late,
                                      int interleave) {
    if (nrc != 1 || n <= 0 || n % 64 || n > 16 * ASIF_NV_MAX_BLOCKS)
        abort();
    __m256 v = _mm256_setzero_ps();
    for (int j = 0; j < n / 64; ++j)
        v = asif_nv_scale_step(v, w + 36UL * j, asif_nv_scale_input(x + 68UL * j, late), interleave);
    float sum = asif_nv_direct_finish(v);
    return late ? 0x1p7f * sum : sum;
}

/* Row entry points have the same type as ggml_vec_dot_t. */
static inline void asif_nv_q8_split(int n, float *y, size_t bs, const void *w, size_t bw,
                                     const void *x, size_t bx, int nrc) {
    (void)bs;
    (void)bw;
    (void)bx;
    *y = asif_nv_scale_row(n, w, x, nrc, 0, 0);
}

static inline void asif_nv_q8_interleave(int n, float *y, size_t bs, const void *w, size_t bw,
                                          const void *x, size_t bx, int nrc) {
    (void)bs;
    (void)bw;
    (void)bx;
    *y = asif_nv_scale_row(n, w, x, nrc, 0, 1);
}

static inline void asif_nv_q8_late(int n, float *y, size_t bs, const void *w, size_t bw,
                                    const void *x, size_t bx, int nrc) {
    (void)bs;
    (void)bw;
    (void)bx;
    *y = asif_nv_scale_row(n, w, x, nrc, 1, 0);
}

/* Reuse pre-scaled activations across contiguous rows. The matrix
 * needs no packing. The temporary holds only one activation vector. */
static inline int asif_nv_scale_matrix(const uint8_t *w, size_t nw, const uint8_t *x, size_t nx,
                                    float *y, size_t rows, int grouped) {
    if (!w || !x || !y || !nx || nx % 68 || nx > 17 * ASIF_NV_MAX_BLOCKS || !rows)
        return 0;
    unsigned groups = (unsigned)(nx / 68);
    size_t stride = 36 * groups;
    if (rows > SIZE_MAX / stride || nw != rows * stride)
        return 0;
    AsIfNVScaleBlock prepared[ASIF_NV_MAX_BLOCKS / 4];
    for (unsigned j = 0; j < groups; j++)
        prepared[j] = asif_nv_scale_input(x + 68UL * j, 0);
    for (; rows >= 4; rows -= 4, w += 4 * stride, y += 4) {
        __m256 z = _mm256_setzero_ps(), v[4] = {z, z, z, z};
        for (unsigned j = 0; j < groups; ++j) {
            const uint8_t *p = w + 36UL * j;
            if (grouped)
                asif_nv_scale_four(v, p, stride, prepared[j]);
            else
                for (unsigned i = 0; i < 4; ++i)
                    v[i] = asif_nv_scale_step(v[i], p + i * stride, prepared[j], 0);
        }
        for (unsigned i = 0; i < 4; ++i)
            y[i] = asif_nv_direct_finish(v[i]);
    }
    for (; rows; rows--, w += stride) {
        __m256 v = _mm256_setzero_ps();
        for (unsigned j = 0; j < groups; ++j)
            v = asif_nv_scale_step(v, w + 36UL * j, prepared[j], grouped);
        *y++ = asif_nv_direct_finish(v);
    }
    return 1;
}

static inline int asif_nv_q8_scaled(const uint8_t *w, size_t nw, const uint8_t *x, size_t nx,
                                    float *y, size_t rows) {
    return asif_nv_scale_matrix(w, nw, x, nx, y, rows, 0);
}

static inline int asif_nv_q8_grouped(const uint8_t *w, size_t nw, const uint8_t *x, size_t nx,
                                     float *y, size_t rows) {
    return asif_nv_scale_matrix(w, nw, x, nx, y, rows, 1);
}
#endif
