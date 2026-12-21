/* Direct GGUF NVFP4 × Q8_0. Requires x86-64-v4, F16C, AVX-512 VNNI
 * and VBMI. Raw ggml row contract: valid records (see ../nv_q8.h),
 * disjoint inputs and destination, nearest-even nontrapping binary32,
 * no status observations. The format decoder is for trusted byte
 * ranges; it does not validate encoded scales or codes at runtime. */
#ifndef ASIF_X86_NV_Q8_DIRECT_H
#define ASIF_X86_NV_Q8_DIRECT_H
#include "../nv_q8.h"
#include <immintrin.h>
#include <stdlib.h>

typedef struct {
    __m512i x, bias;
    float a, b;
} AsIfNVDirectBlock;

static inline float asif_nv_direct_lift(const uint8_t *p) {
    uint16_t h;
    memcpy(&h, p, 2);
    return _cvtsh_ss(h) * 0x1p112f;
}

static inline AsIfNVDirectBlock asif_nv_direct_input(const uint8_t *x) {
    __m256i lo = _mm256_loadu_si256((const __m256i_u *)(x + 2));
    __m256i hi = _mm256_loadu_si256((const __m256i_u *)(x + 36));
    __m512i a = _mm512_inserti64x4(_mm512_castsi256_si512(lo), hi, 1);
    __m512i z = _mm512_setzero_si512();
    __m512i bias = _mm512_sub_epi32(z, _mm512_dpbusd_epi32(z, _mm512_set1_epi8(12), a));
    return (AsIfNVDirectBlock){a, bias, asif_nv_direct_lift(x), asif_nv_direct_lift(x + 34)};
}

/* Four scale bytes per record. Look up the tags for scale/2.
 * Expand each to the low byte of four dwords. Index zero encodes
 * zero, including the masked high bytes. Entry 127 is unused. */
static inline __m512 asif_nv_direct_scale(const uint8_t *w) {
    static const uint8_t tag[128] = {
        0,   40,  48,  52,  56,  58,  60,  62,  64,  65,  66,  67,  68,  69,  70,  71,
        72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,
        88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100, 101, 102, 103,
        104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119,
        120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135,
        136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151,
        152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167,
        168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 0};
    int32_t s;
    memcpy(&s, w, 4);
    const __m512i which = _mm512_setr_epi32(0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3);
    __m512i raw = _mm512_maskz_shuffle_epi8(0x1111111111111111ULL, _mm512_set1_epi32(s), which);
    __m512i e =
        _mm512_permutex2var_epi8(_mm512_loadu_si512(tag), raw, _mm512_loadu_si512(tag + 64));
    return _mm512_castsi512_ps(_mm512_slli_epi32(e, 20));
}

/* Each qword holds one 16-way weight block split into low and high
 * nibbles. Permute qwords into logical order. VPERMB uses the low
 * six index bits, so four copies of the same 16-byte table discard
 * both the upper nibble and spill from the adjacent byte. */
static inline __m512i asif_nv_direct_weight(const uint8_t *w) {
    const __m128i decode = _mm_setr_epi8(12, 13, 14, 15, 16, 18, 20, 24, 12, 11, 10, 9, 8, 6, 4, 0);
    __m256i raw = _mm256_loadu_si256((const __m256i_u *)(w + 4));
    __m512i halves = _mm512_inserti64x4(_mm512_castsi256_si512(raw), _mm256_srli_epi16(raw, 4), 1);
    __m512i q = _mm512_permutexvar_epi64(_mm512_setr_epi64(0, 4, 1, 5, 2, 6, 3, 7), halves);
    return _mm512_permutexvar_epi8(q, _mm512_broadcast_i32x4(decode));
}

static inline __m256 asif_nv_direct_step(__m256 sum, const uint8_t *w, AsIfNVDirectBlock x) {
    __m512 factor = asif_nv_direct_scale(w);
    __m512i dot = _mm512_dpbusd_epi32(x.bias, asif_nv_direct_weight(w), x.x);
    __m512 value = _mm512_cvtepi32_ps(dot);
    __m256 a = _mm256_mul_ps(_mm512_castps512_ps256(factor), _mm256_set1_ps(x.a));
    __m256 b = _mm256_mul_ps(_mm512_extractf32x8_ps(factor, 1), _mm256_set1_ps(x.b));
    sum = _mm256_fmadd_ps(_mm512_castps512_ps256(value), a, sum);
    return _mm256_fmadd_ps(_mm512_extractf32x8_ps(value, 1), b, sum);
}

static inline float asif_nv_direct_finish(__m256 v) {
    __m128 a = _mm_add_ps(_mm256_castps256_ps128(v), _mm256_extractf128_ps(v, 1));
    __m128 b = _mm_add_ps(a, _mm_movehl_ps(a, a));
    return _mm_cvtss_f32(_mm_add_ss(b, _mm_movehdup_ps(b)));
}

/* Row ABI, like ggml_vec_dot_t with nrc == 1. No activation reuse. */
static inline void asif_nv_q8_vec_dot(int n, float *y, size_t bs, const void *w, size_t bw,
                                      const void *x, size_t bx, int nrc) {
    (void)bs;
    (void)bw;
    (void)bx;
    if (nrc != 1 || n <= 0 || n % 64 || n > 16 * ASIF_NV_MAX_BLOCKS)
        abort();
    __m256 v = _mm256_setzero_ps();
    for (int j = 0; j < n / 64; j++)
        v = asif_nv_direct_step(v, (const uint8_t *)w + 36 * j,
                                asif_nv_direct_input((const uint8_t *)x + 68 * j));
    *y = asif_nv_direct_finish(v);
}

/* Contiguous rows, 64 to 4096 columns. No matrix scratch buffer. */
static inline int asif_nv_q8_direct(const uint8_t *w, size_t nw, const uint8_t *x, size_t nx,
                                    float *y, size_t rows) {
    if (!w || !x || !y || !nx || nx % 68 || nx > 17 * ASIF_NV_MAX_BLOCKS || !rows)
        return 0;
    unsigned groups = (unsigned)(nx / 68);
    size_t stride = 36 * groups;
    if (rows > SIZE_MAX / stride || nw != rows * stride)
        return 0;
    AsIfNVDirectBlock prepared[ASIF_NV_MAX_BLOCKS / 4];
    for (unsigned j = 0; j < groups; j++)
        prepared[j] = asif_nv_direct_input(x + 68 * j);
    for (; rows >= 4; rows -= 4, w += 4 * stride, y += 4) {
        __m256 z = _mm256_setzero_ps(), v[4] = {z, z, z, z};
        for (unsigned j = 0; j < groups; ++j) {
            AsIfNVDirectBlock act = prepared[j];
            for (unsigned i = 0; i < 4; ++i)
                v[i] = asif_nv_direct_step(v[i], w + i * stride + 36 * j, act);
        }
        for (unsigned i = 0; i < 4; i++)
            y[i] = asif_nv_direct_finish(v[i]);
    }
    for (; rows; rows--, w += stride) {
        __m256 v = _mm256_setzero_ps();
        for (unsigned j = 0; j < groups; ++j)
            v = asif_nv_direct_step(v, w + 36 * j, prepared[j]);
        *y++ = asif_nv_direct_finish(v);
    }
    return 1;
}
#endif
