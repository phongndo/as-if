/* Shared by product.c and team.c. A and C point at the worker's
 * first row. The column pitch m is for the entire matrix; only the
 * local row count changes when splitting work. */

/* Independent intrinsics controls use the compiler's separate reductions.
 * Preserve both the alternating chains and the initial addition of +0.
 * As for plain_rows, the caller must redo NaN results in ggml. */
static inline __attribute__((always_inline))
__m512 separate(input a, input b, size_t k, unsigned r, unsigned c) {
    __m512 acc[2][12] = {0};
    #pragma clang loop unroll(disable)
    for (size_t l = 0; l < 2*k; l += 128) {
        #pragma clang loop unroll(full)
        for (unsigned p = 0; p < 2; ++p) {
            size_t q = l + 64*p;
            __m512bh y[3];
            #pragma clang loop unroll(full)
            for (unsigned j = 0; j < c; ++j) y[j] = load(b+q+2*k*j);
            #pragma clang loop unroll(full)
            for (unsigned i = 0; i < r; ++i) {
                __m512bh x = load(a+q+2*k*i);
                #pragma clang loop unroll(full)
                for (unsigned j = 0; j < c; ++j)
                    acc[p][r*j+i] = dot(acc[p][r*j+i], x, y[j]);
            }
        }
    }
    __m512 v = _mm512_setzero_ps();
    #pragma clang loop unroll(full)
    for (unsigned i = 0; i < r*c; ++i)
        v[i] = (0.0f + _mm512_reduce_add_ps(acc[0][i])) + _mm512_reduce_add_ps(acc[1][i]);
    return v;
}

#define FIXED(name,r,c,pitch) \
    __attribute__((noinline)) \
    static __m512 plain_##name(const void *x, const void *y, size_t k) { \
        (void)k; \
        return separate(x, y, pitch, r, c); \
    }
#include "fixed.inc"
#undef FIXED

static inline __attribute__((always_inline))
enum matrix_status panels(fixed_fn *call, bool guard, size_t r, size_t width, size_t panel,
                          size_t m, size_t rows, size_t n, size_t k, input a, input b, float *c) {
    if (rows%r || n < width || (width == 1 && n != 1)) return DECLINE;
    unsigned suspect = 0;
    for (size_t h = 0; h < rows; h += panel) {
        size_t end = h+panel < rows ? h+panel : rows;
        for (size_t j = 0; j < n; j += width) {
            size_t start = j+width <= n ? j : n-width;
            for (size_t i = h; i < end; i += r) {
                __m512 v = call(a+2*k*i, b+2*k*start, k);
                if (guard) suspect |= _mm512_fpclass_ps_mask(v, 0x81);
                float *z = c + start*m + i;
                if (r == 4) {
                    if (start == j) _mm_storeu_ps(z, _mm512_castps512_ps128(v));
                    if (start+1 >= j) _mm_storeu_ps(z+m, _mm512_extractf32x4_ps(v, 1));
                    if (width == 3) _mm_storeu_ps(z+2*m, _mm512_extractf32x4_ps(v, 2));
                } else if (r == 6) {
                    __m512i w = _mm512_castps_si512(v);
                    if (start == j) _mm512_mask_storeu_ps(z, 0x3f, v);
                    _mm512_mask_storeu_epi32(z+m, 0x3f, _mm512_alignr_epi32(w, w, 6));
                } else {
                    _mm512_mask_storeu_ps(z, (1u << r)-1, v);
                }
            }
        }
    }
    return suspect ? REDO : READY;
}
