/* Two larger tile shapes for the original batched arithmetic order.
 * Keep 24 chains resident. Reduce the first 16 in parallel, then the
 * last eight using the same 8,4,2,1 tree. */
static inline __m256 packed8(__m512 v[8]) {
    #pragma clang loop unroll(full)
    for (unsigned i = 0; i < 4; ++i)
        v[i] = LEVEL(_mm512_shuffle_f32x4, v[i], v[i+4], 0x44, 0xee);
    __m512 x = LEVEL(_mm512_shuffle_f32x4, v[0], v[2], 0x88, 0xdd);
    __m512 y = LEVEL(_mm512_shuffle_f32x4, v[1], v[3], 0x88, 0xdd);
    __m512 t = LEVEL(_mm512_shuffle_ps, x, y, 0x44, 0xee);
    __m512 u = _mm512_shuffle_f32x4(t, t, 0xee);
    return _mm512_castps512_ps256(LEVEL(_mm512_shuffle_ps, t, u, 0x88, 0xdd));
}

static inline __attribute__((always_inline))
unsigned batch24(unsigned r, unsigned width, bool pack, size_t m, size_t k, input a, input b,
                 float *z, size_t skip) {
    __m512 acc[24] = {0};
    #pragma clang loop unroll(disable)
    for (size_t l = 0; l < 2*k; l += 64) {
        __m512bh y[6];
        #pragma clang loop unroll(full)
        for (unsigned j = 0; j < width; ++j) y[j] = load(b+l+2*k*j);
        #pragma clang loop unroll(full)
        for (unsigned i = 0; i < r; ++i) {
            __m512bh x = load(a+l+2*k*i);
            #pragma clang loop unroll(full)
            for (unsigned j = 0; j < width; ++j)
                acc[r*j+i] = dot(acc[r*j+i], x, y[j]);
        }
    }
    __m512 lo;
    __m256 hi;
    if (pack) {
        lo = packed(acc);
        hi = packed8(acc+16);
    } else {
        #pragma clang loop unroll(full)
        for (unsigned i = 0; i < 16; ++i) lo[i] = _mm512_reduce_add_ps(acc[i]);
        #pragma clang loop unroll(full)
        for (unsigned i = 0; i < 8; ++i) hi[i] = _mm512_reduce_add_ps(acc[16+i]);
    }
    if (r == 4) {
        if (!skip) _mm_storeu_ps(z, _mm512_castps512_ps128(lo));
        if (skip <= 1) _mm_storeu_ps(z+m, _mm512_extractf32x4_ps(lo, 1));
        if (skip <= 2) _mm_storeu_ps(z+2*m, _mm512_extractf32x4_ps(lo, 2));
        if (skip <= 3) _mm_storeu_ps(z+3*m, _mm512_extractf32x4_ps(lo, 3));
        if (skip <= 4) _mm_storeu_ps(z+4*m, _mm256_castps256_ps128(hi));
        _mm_storeu_ps(z+5*m, _mm256_extractf128_ps(hi, 1));
    } else {
        __m512i x = _mm512_castps_si512(lo), y = _mm512_castps_si512(_mm512_zextps256_ps512(hi));
        if (!skip) _mm512_mask_storeu_epi32(z, 0x3f, x);
        if (skip <= 1) _mm512_mask_storeu_epi32(z+m, 0x3f, _mm512_alignr_epi32(y, x, 6));
        if (skip <= 2) _mm512_mask_storeu_epi32(z+2*m, 0x3f, _mm512_alignr_epi32(y, x, 12));
        _mm512_mask_storeu_epi32(z+3*m, 0x3f, _mm512_alignr_epi32(y, y, 2));
    }
    return _mm512_fpclass_ps_mask(lo, 0x81) | _mm256_fpclass_ps_mask(hi, 0x81);
}

static inline __attribute__((always_inline))
enum matrix_status wide(unsigned r, unsigned width, bool pack, size_t m, size_t n, size_t k,
                        input a, input b, float *c) {
    /* tinyBLAS::matmul in the pinned library declines m%4!=0. Its
     * fallback is the two-chain dot, even when a 6x4 tile would fit. */
    if (m%4 || m%r || n < width) return DECLINE;
    size_t panel = r * (k <= 1024 ? 4 : 2);
    unsigned suspect = 0;
    for (size_t h = 0; h < m; h += panel) {
        size_t end = h+panel < m ? h+panel : m;
        for (size_t j = 0; j < n; j += width) {
            size_t start = j+width <= n ? j : n-width;
            for (size_t i = h; i < end; i += r)
                suspect |= batch24(r, width, pack, m, k, a+2*k*i, b+2*k*start,
                                   c+start*m+i, j-start);
        }
    }
    return suspect ? REDO : READY;
}
