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

static inline __m256 asif_nv_scale_step(__m256 sum, const uint8_t *w, AsIfNVScaleBlock x) {
    __m512 scale = asif_nv_scale_expand(w, x.d);
    __m512i dot = _mm512_dpbusd_epi32(x.bias, asif_nv_direct_weight(w), x.x);
    __m512 value = _mm512_cvtepi32_ps(dot);
    sum = _mm256_fmadd_ps(_mm512_castps512_ps256(value), _mm512_castps512_ps256(scale), sum);
    return _mm256_fmadd_ps(_mm512_extractf32x8_ps(value, 1), _mm512_extractf32x8_ps(scale, 1), sum);
}

static inline float asif_nv_scale_row(int n, const uint8_t *w, const uint8_t *x, int nrc, int late) {
    if (nrc != 1 || n <= 0 || n % 64 || n > 16 * ASIF_NV_MAX_BLOCKS)
        abort();
    __m256 v = _mm256_setzero_ps();
    for (int j = 0; j < n / 64; ++j)
        v = asif_nv_scale_step(v, w + 36UL * j, asif_nv_scale_input(x + 68UL * j, late));
    float sum = asif_nv_direct_finish(v);
    return late ? 0x1p7f * sum : sum;
}

/* Row entry points have the same type as ggml_vec_dot_t. */
static inline void asif_nv_q8_split(int n, float *y, size_t bs, const void *w, size_t bw,
                                     const void *x, size_t bx, int nrc) {
    (void)bs;
    (void)bw;
    (void)bx;
    *y = asif_nv_scale_row(n, w, x, nrc, 0);
}

static inline void asif_nv_q8_late(int n, float *y, size_t bs, const void *w, size_t bw,
                                    const void *x, size_t bx, int nrc) {
    (void)bs;
    (void)bw;
    (void)bx;
    *y = asif_nv_scale_row(n, w, x, nrc, 1);
}

/* Reuse pre-scaled activations across contiguous rows. The matrix
 * needs no packing. The temporary holds only one activation vector. */
static inline int asif_nv_q8_scaled(const uint8_t *w, size_t nw, const uint8_t *x, size_t nx,
                                    float *y, size_t rows) {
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
        for (unsigned j = 0; j < groups; ++j)
            for (unsigned i = 0; i < 4; ++i)
                v[i] = asif_nv_scale_step(v[i], w + i * stride + 36UL * j, prepared[j]);
        for (unsigned i = 0; i < 4; ++i)
            y[i] = asif_nv_direct_finish(v[i]);
    }
    for (; rows; rows--, w += stride) {
        __m256 v = _mm256_setzero_ps();
        for (unsigned j = 0; j < groups; ++j)
            v = asif_nv_scale_step(v, w + 36UL * j, prepared[j]);
        *y++ = asif_nv_direct_finish(v);
    }
    return 1;
}
#endif
