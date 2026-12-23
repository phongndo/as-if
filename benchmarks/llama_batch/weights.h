// Products with quantized matrices in one order of additions, see one_order.h. Included by repack.cpp.
//
// 16 matrix rows form a panel. Four codes of each row lie side by side, as vpdpbusd reads them.
// Each row and column has one chain of fused additions over the blocks, for 1 to 12 columns alike:
//
//   Q4_0   sum = fma(dot, row scale * column scale, sum)                as in ggml's repacked kernels
//   Q8_0   eight such chains, one per four codes, then a fixed sum       as in ggml's vec_dot for AVX2
//   Q4_K   one chain for the codes and one for the minima, then a - b    as in ggml's repacked kernel for one column
//   Q6_K   sum = fma(sum of scale * dot, row scale * column scale, sum)
//
// All dots are exact integers, so only the chains have an order. A panel has the size of its rows in
// the file. For one or two columns the kernels prefetch the panel, which does not affect results.
#pragma once

#include "one_order.h"

#include <immintrin.h>
#include <stdint.h>
#include <string.h>

#include <vector>

#ifndef ONE_ORDER_UNROLL
#if defined(__clang__)
#define ONE_ORDER_UNROLL _Pragma("clang loop unroll(full)")
#else
#define ONE_ORDER_UNROLL _Pragma("GCC unroll 64")
#endif
#endif

namespace one_order {

constexpr int COLUMNS = 12;                                                // most columns of one call
constexpr int Q4_0_SOURCE = 18, Q8_0_SOURCE = 34, Q4_K_SOURCE = 144, Q6_K_SOURCE = 210; // bytes of a block in the file
constexpr int Q4_K_PANEL = 16 * Q4_K_SOURCE, Q6_K_PANEL = 16 * Q6_K_SOURCE;             // bytes of a block of 16 rows
constexpr int Q8_K_SOURCE = 292; // { float d; int8_t qs[256]; int16_t bsums[16]; }

static inline int32_t four(const void * p) {
    int32_t x;
    memcpy(&x, p, 4);
    return x;
}
static inline __m512 halves(const void * p) { return _mm512_cvtph_ps(_mm256_loadu_si256((const __m256i *) p)); }

static inline void prefetch_block(const uint8_t * w, int bytes) {
    for (int i = 0; i < bytes; i += 64) { _mm_prefetch((const char *) w + 2 * bytes + i, _MM_HINT_T0); }
}

// ---------------------------------------------------------------- matrix rows to panels

// Q4_0 and Q8_0, with B bytes of codes per block: [blocks][B / 4][16 rows][4], then [blocks][16] F16 scales.
// Codes of Q8_0 are stored plus 128, because vpdpbusd takes one unsigned factor.
template <int B> static void pack_rows(const uint8_t * src, size_t row_bytes, int blocks, uint8_t * dst) {
    uint8_t * scales = dst + (size_t) blocks * B * 16;
    const uint32_t flip = B == 32 ? 0x80808080u : 0u;
    for (int b = 0; b < blocks; b++) {
        for (int r = 0; r < 16; r++) {
            const uint8_t * s = src + r * row_bytes + (size_t) b * (B + 2);
            memcpy(scales + 2 * (16 * b + r), s, 2);
            for (int g = 0; g < B / 4; g++) {
                const uint32_t x = (uint32_t) four(s + 2 + 4 * g) ^ flip;
                memcpy(dst + (size_t) b * B * 16 + 64 * g + 4 * r, &x, 4);
            }
        }
    }
}

// Q4_K: per block 2048 bytes of codes, 192 bytes with the 6-bit scales and minima, 16 F16 d, 16 F16 dmin
static void pack_rows_q4_k(const uint8_t * src, size_t row_bytes, int blocks, uint8_t * dst) {
    for (int b = 0; b < blocks; b++, dst += Q4_K_PANEL) {
        uint8_t scale[128], least[128], * t = dst + 2048;
        for (int r = 0; r < 16; r++) {
            const uint8_t * s = src + r * row_bytes + (size_t) b * Q4_K_SOURCE, * k = s + 4; // { d, dmin, scales[12], qs[128] }
            memcpy(t + 192 + 2 * r, s, 2);
            memcpy(t + 224 + 2 * r, s + 2, 2);
            for (int i = 0; i < 4; i++) { // 6-bit fields as in ggml
                scale[i * 16 + r]       = k[i] & 63;
                least[i * 16 + r]       = k[i + 4] & 63;
                scale[(i + 4) * 16 + r] = (k[i] & 192) >> 2 | (k[i + 8] & 15);
                least[(i + 4) * 16 + r] = (k[i + 4] & 192) >> 2 | k[i + 8] >> 4;
            }
            for (int g = 0; g < 32; g++) { memcpy(dst + 64 * g + 4 * r, s + 16 + 4 * g, 4); }
        }
        for (int i = 0; i < 64; i++) {
            t[i]       = scale[i] | (uint8_t) (least[i] << 6);
            t[64 + i]  = scale[64 + i] | (uint8_t) (least[64 + i] << 6);
            t[128 + i] = least[i] >> 2 | (uint8_t) (least[64 + i] >> 2 << 4);
        }
    }
}

// Q6_K: per block 16 x { low 4 bits of dwords 0 and 1, of dwords 2 and 3, high 2 bits of all four },
// 16 x 16 int8 scales, 16 F16 d
static void pack_rows_q6_k(const uint8_t * src, size_t row_bytes, int blocks, uint8_t * dst) {
    for (int b = 0; b < blocks; b++, dst += Q6_K_PANEL) {
        for (int r = 0; r < 16; r++) {
            const uint8_t * s = src + r * row_bytes + (size_t) b * Q6_K_SOURCE; // { ql[128], qh[64], scales[16], d }
            uint8_t code[256];
            for (int h = 0; h < 2; h++) {
                const uint8_t * low = s + 64 * h, * high = s + 128 + 32 * h;
                for (int i = 0; i < 32; i++) {
                    uint8_t * c = code + 128 * h + i;
                    c[0]  = (low[i] & 15) | (high[i] & 3) << 4;
                    c[32] = (low[i + 32] & 15) | (high[i] >> 2 & 3) << 4;
                    c[64] = low[i] >> 4 | (high[i] >> 4 & 3) << 4;
                    c[96] = low[i + 32] >> 4 | (high[i] >> 6) << 4;
                }
            }
            for (int j = 0; j < 16; j++) {
                uint8_t * d = dst + 192 * j + 4 * r;
                const uint8_t * x = code + 16 * j;
                for (int i = 0; i < 4; i++) {
                    d[i]       = (x[i] & 15) | (x[4 + i] & 15) << 4;
                    d[64 + i]  = (x[8 + i] & 15) | (x[12 + i] & 15) << 4;
                    d[128 + i] = x[i] >> 4 | (x[4 + i] >> 4) << 2 | (x[8 + i] >> 4) << 4 | (x[12 + i] >> 4) << 6;
                }
                dst[3072 + 16 * j + r] = s[192 + j];
            }
            memcpy(dst + 3328 + 2 * r, s + 208, 2);
        }
    }
}

// ---------------------------------------------------------------- columns

// quantize_row_q8_K_ref of ggml with the same bytes. Returns false for tiny, huge and NaN blocks: ggml's code has to run.
static bool quantize_q8_k(const float * x, uint8_t * y, int64_t size) {
    for (int64_t b = 0; b < size / 256; b++, x += 256, y += Q8_K_SOURCE) {
        __m512 most = _mm512_setzero_ps();
        __mmask16 nan = 0;
        for (int i = 0; i < 256; i += 16) {
            const __m512 v = _mm512_loadu_ps(x + i);
            nan |= _mm512_cmp_ps_mask(v, v, _CMP_UNORD_Q);
            most = _mm512_max_ps(most, _mm512_abs_ps(v));
        }
        const float top = _mm512_reduce_max_ps(most);
        if (nan || !(top >= 0x1p-100f && top < 0x1p120f)) { return false; }
        float first = 0; // the first element of the largest magnitude, with its sign
        for (int i = 0; i < 256; i += 16) {
            const __mmask16 e = _mm512_cmp_ps_mask(_mm512_abs_ps(_mm512_loadu_ps(x + i)), _mm512_set1_ps(top), _CMP_EQ_OQ);
            if (e) {
                first = x[i + __builtin_ctz(e)];
                break;
            }
        }
        const float inverse = -127.f / first, d = 1 / inverse;
        for (int i = 0; i < 16; i++) {
            const __m512i q = _mm512_min_epi32(
                _mm512_cvtps_epi32(_mm512_mul_ps(_mm512_set1_ps(inverse), _mm512_loadu_ps(x + 16 * i))), _mm512_set1_epi32(127));
            const int16_t sum = (int16_t) _mm512_reduce_add_epi32(q);
            _mm_storeu_si128((__m128i *) (y + 4 + 16 * i), _mm512_cvtepi32_epi8(q));
            memcpy(y + 260 + 2 * i, &sum, 2);
        }
        memcpy(y, &d, 4);
    }
    return true;
}

// C columns for tile_q4_0: codes [blocks][C][32], scales [blocks][C], -8 * sum of the codes [blocks][C]
static void pack_columns_q4_0(const uint8_t * const * rows, int C, int blocks, int8_t * codes, float * scales, int32_t * bias) {
    for (int b = 0; b < blocks; b++) {
        for (int c = 0; c < C; c++) {
            const uint8_t * s = rows[c] + (size_t) b * Q8_0_SOURCE;
            const __m256i v = _mm256_loadu_si256((const __m256i *) (s + 2));
            const __m256i w = _mm256_madd_epi16(_mm256_maddubs_epi16(_mm256_set1_epi8(1), v), _mm256_set1_epi16(-8));
            __m128i t = _mm_add_epi32(_mm256_castsi256_si128(w), _mm256_extracti128_si256(w, 1));
            t = _mm_add_epi32(t, _mm_shuffle_epi32(t, 0x4e));
            t = _mm_add_epi32(t, _mm_shuffle_epi32(t, 0xb1));
            uint16_t h;
            memcpy(&h, s, 2);
            _mm256_storeu_si256((__m256i *) (codes + ((size_t) b * C + c) * 32), v);
            scales[b * C + c] = _cvtsh_ss(h);
            bias[b * C + c] = _mm_cvtsi128_si32(t);
        }
    }
}

// One column for tile_q8_0: codes [blocks][32], -128 * sums of four codes [blocks][8], scales [blocks].
// Returns whether a code is -128. That needs a NaN or an infinity. ggml's product wraps there.
static bool pack_column_q8_0(const uint8_t * row, int blocks, int8_t * codes, float * scales, int32_t * bias) {
    __m256i least = _mm256_setzero_si256();
    for (int b = 0; b < blocks; b++) {
        const uint8_t * s = row + (size_t) b * Q8_0_SOURCE;
        const __m256i v = _mm256_loadu_si256((const __m256i *) (s + 2));
        uint16_t h;
        memcpy(&h, s, 2);
        least = _mm256_min_epi8(least, v);
        _mm256_storeu_si256((__m256i *) (codes + (size_t) b * 32), v);
        _mm256_storeu_si256((__m256i *) (bias + (size_t) b * 8),
                            _mm256_madd_epi16(_mm256_maddubs_epi16(_mm256_set1_epi8(1), v), _mm256_set1_epi16(-128)));
        scales[b] = _cvtsh_ss(h);
    }
    return _mm256_cmpeq_epi8_mask(least, _mm256_set1_epi8(-128)) != 0;
}

// C columns for tile_q4_k and tile_q6_k: codes [blocks][64][C] dwords, scales [blocks][C], and sums of the codes.
// Q4_K: [blocks][4][C] pairs of sums of 32 codes. Q6_K: [blocks][16][C], -32 * the sums of 16 codes.
static void pack_columns_k(bool six, const uint8_t * const * rows, int C, int blocks, int32_t * codes, float * scales, int32_t * sums) {
    for (int b = 0; b < blocks; b++) {
        for (int c = 0; c < C; c++) {
            const uint8_t * s = rows[c] + (size_t) b * Q8_K_SOURCE;
            memcpy(&scales[b * C + c], s, 4);
            for (int g = 0; g < 64; g++) { codes[((size_t) b * 64 + g) * C + c] = four(s + 4 + 4 * g); }
            if (six) {
                for (int j = 0; j < 16; j++) {
                    int16_t x;
                    memcpy(&x, s + 260 + 2 * j, 2);
                    sums[((size_t) b * 16 + j) * C + c] = -32 * (int32_t) x;
                }
            } else {
                const __m256i v = _mm256_loadu_si256((const __m256i *) (s + 260));
                const __m128i h = _mm_hadd_epi16(_mm256_castsi256_si128(v), _mm256_extracti128_si256(v, 1));
                for (int j = 0; j < 4; j++) { sums[((size_t) b * 4 + j) * C + c] = four((const char *) &h + 4 * j); }
            }
        }
    }
}

// ---------------------------------------------------------------- tiles: a panel and C columns

template <int C>
static void tile_q4_0(int blocks, const uint8_t * w, const int8_t * codes, const float * scales, const int32_t * bias, float * const * out) {
    const uint8_t * d = w + (size_t) blocks * 256;
    const __m512i low = _mm512_set1_epi8(15);
    __m512 sum[C];
    ONE_ORDER_UNROLL for (int c = 0; c < C; c++) { sum[c] = _mm512_setzero_ps(); }
    for (int b = 0; b < blocks; b++, w += 256, d += 32, codes += 32 * C, scales += C, bias += C) {
        __m512i dot[C];
        ONE_ORDER_UNROLL for (int c = 0; c < C; c++) { dot[c] = _mm512_set1_epi32(bias[c]); }
        ONE_ORDER_UNROLL for (int g = 0; g < 4; g++) {
            const __m512i raw = _mm512_loadu_si512(w + 64 * g);
            const __m512i x = _mm512_and_si512(raw, low), y = _mm512_and_si512(_mm512_srli_epi16(raw, 4), low);
            ONE_ORDER_UNROLL for (int c = 0; c < C; c++) {
                dot[c] = _mm512_dpbusd_epi32(dot[c], x, _mm512_set1_epi32(four(codes + 32 * c + 4 * g)));
            }
            ONE_ORDER_UNROLL for (int c = 0; c < C; c++) {
                dot[c] = _mm512_dpbusd_epi32(dot[c], y, _mm512_set1_epi32(four(codes + 32 * c + 16 + 4 * g)));
            }
        }
        const __m512 s = halves(d);
        ONE_ORDER_UNROLL for (int c = 0; c < C; c++) {
            sum[c] = _mm512_fmadd_ps(_mm512_cvtepi32_ps(dot[c]), _mm512_mul_ps(s, _mm512_set1_ps(scales[c])), sum[c]);
        }
    }
    ONE_ORDER_UNROLL for (int c = 0; c < C; c++) { _mm512_storeu_ps(out[c], sum[c]); }
}

// One column and two panels, `panel` bytes apart
static void tile_q4_0_two(int blocks, const uint8_t * w, size_t panel, const int8_t * codes, const float * scales, const int32_t * bias, float * out) {
    const uint8_t * d = w + (size_t) blocks * 256;
    const __m512i low = _mm512_set1_epi8(15);
    __m512 sum[2] = { _mm512_setzero_ps(), _mm512_setzero_ps() };
    for (int b = 0; b < blocks; b++, w += 256, d += 32, codes += 32) {
        __m512i dot[2] = { _mm512_set1_epi32(bias[b]), _mm512_set1_epi32(bias[b]) };
        ONE_ORDER_UNROLL for (int g = 0; g < 4; g++) {
            const __m512i x = _mm512_set1_epi32(four(codes + 4 * g)), y = _mm512_set1_epi32(four(codes + 16 + 4 * g));
            ONE_ORDER_UNROLL for (int r = 0; r < 2; r++) {
                const __m512i raw = _mm512_loadu_si512(w + r * panel + 64 * g);
                dot[r] = _mm512_dpbusd_epi32(dot[r], _mm512_and_si512(raw, low), x);
                dot[r] = _mm512_dpbusd_epi32(dot[r], _mm512_and_si512(_mm512_srli_epi16(raw, 4), low), y);
            }
        }
        ONE_ORDER_UNROLL for (int r = 0; r < 2; r++) {
            sum[r] = _mm512_fmadd_ps(_mm512_cvtepi32_ps(dot[r]), _mm512_mul_ps(halves(d + r * panel), _mm512_set1_ps(scales[b])), sum[r]);
        }
    }
    _mm512_storeu_ps(out, sum[0]);
    _mm512_storeu_ps(out + 16, sum[1]);
}

// R panels and one column, the blocks [from, to). The caller keeps the 8 chains of each panel.
template <int R>
static void tile_q8_0(int blocks, int from, int to, const uint8_t * w, size_t panel, const int8_t * codes, const float * scales, const int32_t * bias, __m512 * chains) {
    const uint8_t * d = w + (size_t) blocks * 512;
    __m512 sum[R][8];
    ONE_ORDER_UNROLL for (int i = 0; i < 8 * R; i++) { sum[i / 8][i % 8] = chains[i]; }
    for (int b = from; b < to; b++) {
        __m512 s[R];
        ONE_ORDER_UNROLL for (int r = 0; r < R; r++) { s[r] = _mm512_mul_ps(halves(d + r * panel + 32 * b), _mm512_set1_ps(scales[b])); }
        ONE_ORDER_UNROLL for (int g = 0; g < 8; g++) {
            const __m512i start = _mm512_set1_epi32(bias[8 * b + g]), x = _mm512_set1_epi32(four(codes + 32 * b + 4 * g));
            ONE_ORDER_UNROLL for (int r = 0; r < R; r++) {
                const __m512i dot = _mm512_dpbusd_epi32(start, _mm512_loadu_si512(w + r * panel + 512 * b + 64 * g), x);
                sum[r][g] = _mm512_fmadd_ps(s[r], _mm512_cvtepi32_ps(dot), sum[r][g]);
            }
        }
    }
    ONE_ORDER_UNROLL for (int i = 0; i < 8 * R; i++) { chains[i] = sum[i / 8][i % 8]; }
}
static inline __m512 sum_chains(const __m512 * a) { // hsum_float_8 of ggml
    const __m512 x = _mm512_add_ps(_mm512_add_ps(a[4], a[0]), _mm512_add_ps(a[6], a[2]));
    return _mm512_add_ps(x, _mm512_add_ps(_mm512_add_ps(a[5], a[1]), _mm512_add_ps(a[7], a[3])));
}

// The scales of one Q4_K block of a panel, ready for use
struct scales_q4_k {
    __m512i scale[8]; // int32
    __m512i least[4]; // pairs of int16
    __m512  d, dmin;
};
static inline void unpack_scales(const uint8_t * t, scales_q4_k * o) {
    const __m512i a = _mm512_loadu_si512(t), b = _mm512_loadu_si512(t + 64), c = _mm512_loadu_si512(t + 128);
    const __m512i six = _mm512_set1_epi8(63), two = _mm512_set1_epi8(3), four_high = _mm512_set1_epi8(0x3c);
    alignas(64) uint8_t scale[128], least[128];
    _mm512_store_si512(scale, _mm512_and_si512(a, six));
    _mm512_store_si512(scale + 64, _mm512_and_si512(b, six));
    _mm512_store_si512(least, _mm512_or_si512(_mm512_and_si512(_mm512_srli_epi16(a, 6), two), _mm512_and_si512(_mm512_slli_epi16(c, 2), four_high)));
    _mm512_store_si512(least + 64, _mm512_or_si512(_mm512_and_si512(_mm512_srli_epi16(b, 6), two), _mm512_and_si512(_mm512_srli_epi16(c, 2), four_high)));
    for (int i = 0; i < 8; i++) { o->scale[i] = _mm512_cvtepu8_epi32(_mm_load_si128((const __m128i *) (scale + 16 * i))); }
    for (int i = 0; i < 4; i++) {
        const __m128i x = _mm_load_si128((const __m128i *) (least + 32 * i)), y = _mm_load_si128((const __m128i *) (least + 32 * i + 16));
        o->least[i] = _mm512_cvtepu8_epi16(_mm256_set_m128i(_mm_unpackhi_epi8(x, y), _mm_unpacklo_epi8(x, y)));
    }
    o->d    = halves(t + 192);
    o->dmin = halves(t + 224);
}

// `ready` holds the scales of the whole panel, or is null. Then they are unpacked on the way.
template <int C>
static void tile_q4_k(int blocks, const uint8_t * w, const scales_q4_k * ready, const int32_t * codes, const float * scales, const int32_t * sums, float * const * out) {
    const __m512i low = _mm512_set1_epi8(15);
    __m512 sum[C], minus[C];
    scales_q4_k own;
    for (int c = 0; c < C; c++) { sum[c] = minus[c] = _mm512_setzero_ps(); }
    for (int b = 0; b < blocks; b++, w += Q4_K_PANEL, scales += C, sums += 4 * C) {
        if (!ready) { unpack_scales(w + 2048, &own); }
        const scales_q4_k * s = ready ? ready + b : &own;
        if (C <= 2) { prefetch_block(w, Q4_K_PANEL); }
        __m512i total[C];
        ONE_ORDER_UNROLL for (int c = 0; c < C; c++) { total[c] = _mm512_setzero_si512(); }
        for (int j = 0; j < 4; j++) {
            ONE_ORDER_UNROLL for (int h = 0; h < 2; h++) {
                __m512i dot[C];
                ONE_ORDER_UNROLL for (int c = 0; c < C; c++) { dot[c] = _mm512_setzero_si512(); }
                ONE_ORDER_UNROLL for (int g = 0; g < 8; g++) {
                    const __m512i raw = _mm512_loadu_si512(w + 512 * j + 64 * g);
                    const __m512i x = _mm512_and_si512(h ? _mm512_srli_epi16(raw, 4) : raw, low);
                    ONE_ORDER_UNROLL for (int c = 0; c < C; c++) { dot[c] = _mm512_dpbusd_epi32(dot[c], x, _mm512_set1_epi32(codes[g * C + c])); }
                }
                codes += 8 * C;
                ONE_ORDER_UNROLL for (int c = 0; c < C; c++) { total[c] = _mm512_add_epi32(total[c], _mm512_mullo_epi32(dot[c], s->scale[2 * j + h])); }
            }
        }
        ONE_ORDER_UNROLL for (int c = 0; c < C; c++) {
            sum[c] = _mm512_fmadd_ps(_mm512_cvtepi32_ps(total[c]), _mm512_mul_ps(s->d, _mm512_set1_ps(scales[c])), sum[c]);
        }
        ONE_ORDER_UNROLL for (int c = 0; c < C; c++) {
            __m512i m = _mm512_madd_epi16(s->least[0], _mm512_set1_epi32(sums[c]));
            ONE_ORDER_UNROLL for (int j = 1; j < 4; j++) { m = _mm512_dpwssd_epi32(m, s->least[j], _mm512_set1_epi32(sums[j * C + c])); }
            minus[c] = _mm512_fmadd_ps(_mm512_cvtepi32_ps(m), _mm512_mul_ps(s->dmin, _mm512_set1_ps(scales[c])), minus[c]);
        }
    }
    for (int c = 0; c < C; c++) { _mm512_storeu_ps(out[c], _mm512_sub_ps(sum[c], minus[c])); }
}

template <int C>
static void tile_q6_k(int blocks, const uint8_t * w, const scales_q4_k *, const int32_t * codes, const float * scales, const int32_t * sums, float * const * out) {
    const __m512i low = _mm512_set1_epi8(15), six = _mm512_set1_epi8(63);
    // the low four bits of x and the bits above them of y
    const auto join = [&](__m512i x, __m512i y) { return _mm512_and_si512(_mm512_ternarylogic_epi32(low, x, y, 0xca), six); };
    __m512 sum[C];
    for (int c = 0; c < C; c++) { sum[c] = _mm512_setzero_ps(); }
    for (int b = 0; b < blocks; b++, w += Q6_K_PANEL, scales += C) {
        if (C <= 2) { prefetch_block(w, Q6_K_PANEL); }
        __m512i total[C];
        ONE_ORDER_UNROLL for (int c = 0; c < C; c++) { total[c] = _mm512_setzero_si512(); }
        for (int j = 0; j < 16; j++, codes += 4 * C, sums += C) {
            const __m512i a = _mm512_loadu_si512(w + 192 * j), e = _mm512_loadu_si512(w + 192 * j + 64), h = _mm512_loadu_si512(w + 192 * j + 128);
            const __m512i x[4] = { join(a, _mm512_slli_epi16(h, 4)), join(_mm512_srli_epi16(a, 4), _mm512_slli_epi16(h, 2)),
                                   join(e, h), join(_mm512_srli_epi16(e, 4), _mm512_srli_epi16(h, 2)) };
            const __m512i s = _mm512_cvtepi8_epi32(_mm_loadu_si128((const __m128i *) (w + 3072 + 16 * j)));
            __m512i dot[C];
            ONE_ORDER_UNROLL for (int c = 0; c < C; c++) { dot[c] = _mm512_set1_epi32(sums[c]); }
            ONE_ORDER_UNROLL for (int g = 0; g < 4; g++) {
                ONE_ORDER_UNROLL for (int c = 0; c < C; c++) { dot[c] = _mm512_dpbusd_epi32(dot[c], x[g], _mm512_set1_epi32(codes[g * C + c])); }
            }
            ONE_ORDER_UNROLL for (int c = 0; c < C; c++) { total[c] = _mm512_add_epi32(total[c], _mm512_mullo_epi32(dot[c], s)); }
        }
        const __m512 d = halves(w + 3328);
        ONE_ORDER_UNROLL for (int c = 0; c < C; c++) {
            sum[c] = _mm512_fmadd_ps(_mm512_cvtepi32_ps(total[c]), _mm512_mul_ps(d, _mm512_set1_ps(scales[c])), sum[c]);
        }
    }
    for (int c = 0; c < C; c++) { _mm512_storeu_ps(out[c], sum[c]); }
}

using tile_0 = void (*)(int, const uint8_t *, const int8_t *, const float *, const int32_t *, float * const *);
using tile_k = void (*)(int, const uint8_t *, const scales_q4_k *, const int32_t *, const float *, const int32_t *, float * const *);
#define ONE_ORDER_TILES(f) { nullptr, f<1>, f<2>, f<3>, f<4>, f<5>, f<6>, f<7>, f<8>, f<9>, f<10>, f<11>, f<12> }
static const tile_0 TILES_Q4_0[COLUMNS + 1] = ONE_ORDER_TILES(tile_q4_0);
static const tile_k TILES_Q4_K[COLUMNS + 1] = ONE_ORDER_TILES(tile_q4_k);
static const tile_k TILES_Q6_K[COLUMNS + 1] = ONE_ORDER_TILES(tile_q6_k);
#undef ONE_ORDER_TILES

} // namespace one_order
