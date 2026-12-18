#include "product.h"
#include "../../kernels/x86_64/dot.h"
#include "../../kernels/x86_64/fixed.h"

/* The pinned library uses the usual masked, gradual, nearest-even FP
 * environment. Only output bits are compared; sticky flags may differ. */
typedef const unsigned char *input;

static inline __m512bh load(input p) {
    return (__m512bh)_mm512_loadu_si512(p);
}

static inline __m512 dot(__m512 c, __m512bh a, __m512bh b) {
    return _mm512_dpbf16_ps(c, a, b);
}

static inline float combine(__m512 x, __m512 y) {
    double v = 0.0;
    v += (double)_mm512_reduce_add_ps(x);
    v += (double)_mm512_reduce_add_ps(y);
    return (float)v;
}

/* Separate trees, same reuse and ABI as the assembly. */
__attribute__((noinline))
static __m256 plain_rows(input a, input b, size_t k) {
    __m512 acc[2][8] = {0};
    for (size_t l = 0; l < 2*k; l += 128) {
        #pragma clang loop unroll(full)
        for (unsigned p = 0; p < 2; ++p) {
            size_t q = l + 64*p;
            __m512bh y0 = load(b+q), y1 = load(b+q+2*k);
            #pragma clang loop unroll(full)
            for (unsigned i = 0; i < 4; ++i) {
                __m512bh x = load(a+q+2*k*i);
                acc[p][i] = dot(acc[p][i], x, y0);
                acc[p][i+4] = dot(acc[p][i+4], x, y1);
            }
        }
    }
    __m256 v;
    #pragma clang loop unroll(full)
    for (unsigned i = 0; i < 8; ++i)
        v[i] = combine(acc[0][i], acc[1][i]);
    return v;
}

/* Pack 16 independent reductions in the same order as Dot.tree. */
#define LEVEL(shuffle, x, y, lo, hi) \
    _mm512_add_ps(shuffle((x), (y), lo), shuffle((x), (y), hi))

static inline __m512 packed(__m512 v[16]) {
    #pragma clang loop unroll(full)
    for (unsigned i = 0; i < 4; ++i) {
        __m512 x = LEVEL(_mm512_shuffle_f32x4, v[i], v[i+4], 0x44, 0xee);
        __m512 y = LEVEL(_mm512_shuffle_f32x4, v[i+8], v[i+12], 0x44, 0xee);
        v[i] = LEVEL(_mm512_shuffle_f32x4, x, y, 0x88, 0xdd);
    }
    __m512 x = LEVEL(_mm512_shuffle_ps, v[0], v[1], 0x44, 0xee);
    __m512 y = LEVEL(_mm512_shuffle_ps, v[2], v[3], 0x44, 0xee);
    return LEVEL(_mm512_shuffle_ps, x, y, 0x88, 0xdd);
}

static inline __m512 batch(input a, input b, size_t k, bool pack) {
    __m512 acc[16] = {0};
    for (size_t l = 0; l < 2*k; l += 64) {
        __m512bh y[4];
        #pragma clang loop unroll(full)
        for (unsigned j = 0; j < 4; ++j) y[j] = load(b+l+2*k*j);
        #pragma clang loop unroll(full)
        for (unsigned i = 0; i < 4; ++i) {
            __m512bh x = load(a+l+2*k*i);
            #pragma clang loop unroll(full)
            for (unsigned j = 0; j < 4; ++j)
                acc[4*j+i] = dot(acc[4*j+i], x, y[j]);
        }
    }
    if (pack) return packed(acc);
    __m512 v;
    #pragma clang loop unroll(full)
    for (unsigned i = 0; i < 16; ++i) v[i] = _mm512_reduce_add_ps(acc[i]);
    return v;
}

__attribute__((noinline))
static __m512 packed_batch(input a, input b, size_t k) { return batch(a, b, k, true); }
__attribute__((noinline))
static __m512 plain_batch(input a, input b, size_t k) { return batch(a, b, k, false); }

#include "fixed.h"
#include "batch24.h"

/* Keep a short panel of weight rows hot while traversing B. For a short
 * last tile, use a complete pair or quartet ending at n and store only
 * the missing columns. Never form an out-of-range pointer for a load. */
static inline enum matrix_status traverse(enum product which, row_fn *row, size_t m, size_t n,
                                          size_t k, input a, input b, float *c) {
    unsigned suspect = 0;
    size_t width = which >= PLAIN_BATCH ? 4 : 2;
    size_t panel = k <= 1024 ? 16 : 8;
    for (size_t h = 0; h < m; h += panel) {
        size_t end = h+panel < m ? h+panel : m;
        for (size_t j = 0; j < n; j += width) {
            size_t start = j+width <= n ? j : n-width;
            input y = b + 2*k*start;
            for (size_t i = h; i < end; i += 4) {
                input x = a + 2*k*i;
                float *z = c + start*m + i;
                if (which == GGML_ROWS) {
                    for (size_t col = j-start; col < 2; ++col)
                        for (size_t r = 0; r < 4; ++r)
                            row((int)k, z+col*m+r, x+2*k*r, y+2*k*col);
                } else if (width == 2) {
                    __m256 v = which == PACKED_ROWS ? as_if_bf16_4x2(x, y, k) :
                               which == NARROW_ROWS ? as_if_bf16_4x2_narrow(x, y, k) :
                               plain_rows(x, y, k);
                    if (which == PLAIN_ROWS) suspect |= _mm256_fpclass_ps_mask(v, 0x81);
                    if (start == j) _mm_storeu_ps(z, _mm256_castps256_ps128(v));
                    _mm_storeu_ps(z+m, _mm256_extractf128_ps(v, 1));
                } else {
                    __m512 v = which == PACKED_BATCH ? packed_batch(x, y, k) : plain_batch(x, y, k);
                    suspect |= _mm512_fpclass_ps_mask(v, 0x81);
                    if (start == j) _mm_storeu_ps(z, _mm512_castps512_ps128(v));
                    if (start+1 >= j) _mm_storeu_ps(z+m, _mm512_extractf32x4_ps(v, 1));
                    if (start+2 >= j) _mm_storeu_ps(z+2*m, _mm512_extractf32x4_ps(v, 2));
                    _mm_storeu_ps(z+3*m, _mm512_extractf32x4_ps(v, 3));
                }
            }
        }
    }
    return suspect ? REDO : READY;
}

enum matrix_status matrix_product(enum product which, row_fn *row, int64_t m, int64_t n, int64_t k,
                                  const void *a, int64_t lda, const void *b, int64_t ldb,
                                  float *c, int64_t ldc) {
    if ((unsigned)which >= PRODUCT_COUNT || (which == GGML_ROWS && !row)) return DECLINE;
    if (m <= 0 || k <= 0 || k % 64 || n <= 0 ||
        lda != k || ldb != k || ldc != m || k > INT32_MAX-128 || n > INT32_MAX ||
        m > INT32_MAX || (_mm_getcsr() & 0xffc0) != 0x1f80)
        return DECLINE;
    if (which <= PACKED_BATCH) {
        if (m % 4 || n < (which >= PLAIN_BATCH ? 4 : 2)) return DECLINE;
        return traverse(which, row, m, n, k, a, b, c);
    }
    switch (which) {
    case PACKED_4x6: return wide(4, 6, true, m, n, k, a, b, c);
    case PACKED_6x4: return wide(6, 4, true, m, n, k, a, b, c);
    case PLAIN_4x6: return wide(4, 6, false, m, n, k, a, b, c);
    case PLAIN_6x4: return wide(6, 4, false, m, n, k, a, b, c);
    default: return fixed(which, row, m, n, k, a, b, c);
    }
}
