/* Interleave pairs in place: the even inputs widen by shifting, the odd
 * by clearing the low half. Rounding then operates on 16-bit words.
 * Compare the unconditional and no-midpoint paths to an independent
 * AVX-512 round-to-odd control with the same memory layout. */
#include <immintrin.h>
#include <stdint.h>

#if defined(__AVX512BW__)
#define WIDTH 32
#define ROW(name) zen_##name##_bfloat_fma
#else
#define WIDTH 16
#define ROW(name) v3_##name##_bfloat_fma
#endif

typedef uint16_t words __attribute__((ext_vector_type(WIDTH)));
typedef int16_t signed_words __attribute__((ext_vector_type(WIDTH)));
typedef uint32_t pairs __attribute__((ext_vector_type(WIDTH/2)));
typedef float wide __attribute__((ext_vector_type(WIDTH/2)));

enum strategy { pack, test, dual };

static inline pairs fma32(pairs a, pairs b, pairs c, enum strategy method) {
#if defined(__AVX512BW__)
    if (method == dual) {
        __m512 lo = _mm512_fmadd_round_ps((wide)a, (wide)b, (wide)c,
                                          _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC);
        __m512 hi = _mm512_fmadd_round_ps((wide)a, (wide)b, (wide)c,
                                          _MM_FROUND_TO_POS_INF | _MM_FROUND_NO_EXC);
        __mmask16 k = _mm512_test_epi32_mask((__m512i)lo, _mm512_set1_epi32(1));
        return (pairs)_mm512_mask_blend_ps(k, hi, lo);
    }
#else
    (void)method;
#endif
    return (pairs)__builtin_elementwise_fma((wide)a, (wide)b, (wide)c);
}

static inline words block(words a, words b, words c, enum strategy method) {
    pairs e = fma32((pairs)a << 16, (pairs)b << 16, (pairs)c << 16, method);
    pairs o = fma32((pairs)a & 0xffff0000u, (pairs)b & 0xffff0000u,
                    (pairs)c & 0xffff0000u, method);
    words h = (words)((e >> 16) | (o & 0xffff0000u));
    words l = (words)((e & 0xffff) | (o << 16));
    if (method == test && !__builtin_reduce_or(l == (words)0x8000))
        return h - (words)((signed_words)l >> 15);
    words q = h << 15;
    if (method != dual) {
        words z = c & 0x7fff;
        signed_words diff = (signed_words)((h & 0x7fff) - z);
        signed_words far = (z != 0) & (diff > 2047);
        q = far ? ~(h ^ c) : q;
    }
    signed_words carry = ((signed_words)q >> 15) < (signed_words)(l + (words)0x8000);
    return h - (words)carry;
}

static inline void full(const uint16_t *a, const uint16_t *b, const uint16_t *c,
                        uint16_t *out, enum strategy method) {
    words x, y, z;
    __builtin_memcpy(&x, a, sizeof x);
    __builtin_memcpy(&y, b, sizeof y);
    __builtin_memcpy(&z, c, sizeof z);
    words r = block(x, y, z, method);
    __builtin_memcpy(out, &r, sizeof r);
}

static inline __attribute__((always_inline)) void
rows(const uint16_t *restrict a, const uint16_t *restrict b,
     const uint16_t *restrict c, uint16_t *restrict out, size_t n, enum strategy method) {
    size_t i = 0;
    for (; n - i >= WIDTH; i += WIDTH) full(a+i, b+i, c+i, out+i, method);
    if (n == i) return;
#if defined(__AVX512BW__)
    __mmask32 k = (1u << (n-i)) - 1;
    words r = block((words)_mm512_maskz_loadu_epi16(k, a+i),
                    (words)_mm512_maskz_loadu_epi16(k, b+i),
                    (words)_mm512_maskz_loadu_epi16(k, c+i), method);
    _mm512_mask_storeu_epi16(out+i, k, (__m512i)r);
#else
    // AVX2 lacks masked halfword loads. Repeat a suffix of the preceding
    // block if there is one. Disjoint inputs and output make that safe.
    if (i) {
        i = n - WIDTH;
        full(a+i, b+i, c+i, out+i, method);
    } else {
        for (; i < n; ++i) {
            uint32_t z = (uint32_t)c[i] << 16;
            float x = __builtin_bit_cast(float, (uint32_t)a[i] << 16);
            float y = __builtin_bit_cast(float, (uint32_t)b[i] << 16);
            float v = __builtin_fmaf(x, y, __builtin_bit_cast(float, z));
            uint32_t r = __builtin_bit_cast(uint32_t, v), m = z & 0x7fffffff;
            unsigned inc = m && m + 0x08000000 <= (r & 0x7fffffff)
                ? ((r ^ z) >> 31) ^ 1 : (r >> 16) & 1;
            out[i] = (uint16_t)((r + 32767 + inc) >> 16);
        }
    }
#endif
}

#define EMIT(method)                                                              \
void ROW(method)(const uint16_t *restrict a, const uint16_t *restrict b,           \
                 const uint16_t *restrict c, uint16_t *restrict out, size_t n) {   \
    rows(a, b, c, out, n, method);                                                 \
}
EMIT(pack)
EMIT(test)
#if defined(__AVX512BW__)
EMIT(dual)
#endif
