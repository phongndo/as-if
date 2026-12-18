/* Independent BF16 control: a binary64 product, Knuth TwoSum and a
 * round-to-odd adjustment before direct narrowing. See docs/bfone.md.
 * Build with ordinary IEEE operations, no contraction or reassociation.
 * A full vector holds 4 doubles on AVX2 or 8 on AVX-512. */
#include <stdint.h>
#include <string.h>
#include <immintrin.h>

#ifdef __AVX512F__
#define NAME zen_two_bfloat_fma
enum { lanes = 8 };
#else
#define NAME v3_two_bfloat_fma
enum { lanes = 4 };
#endif

typedef uint16_t words __attribute__((ext_vector_type(lanes)));
typedef uint32_t dwords __attribute__((ext_vector_type(lanes)));
typedef uint64_t qwords __attribute__((ext_vector_type(lanes)));
typedef float singles __attribute__((ext_vector_type(lanes)));
typedef double doubles __attribute__((ext_vector_type(lanes)));

static inline doubles widen(words x) {
    dwords bits = __builtin_convertvector(x, dwords) << 16;
    return __builtin_convertvector(__builtin_bit_cast(singles, bits), doubles);
}

static inline words block(words a, words b, words c) {
    // Exact finite product, exponent range [-266,255]. With gradual
    // underflow every finite partial sum and residual fits the exponent
    // range of binary64. Preserve the original sum's zero sign.
    doubles p = widen(a) * widen(b), d = widen(c);
    doubles s = p + d;
    doubles t = s - p;
    doubles e = (p - (s - t)) + (d - t);
    qwords u = __builtin_bit_cast(qwords, s);
    qwords v = __builtin_bit_cast(qwords, e);
    qwords m = u & INT64_MAX;
    // Move even inexact sums by one step toward the exact value.
    // A nonfinite sum bypasses this step.
    qwords move = 1 - (((u ^ v) >> 63) << 1);
    m += ((e != 0) & ((u & 1) == 0) & (m < UINT64_C(0x7ff0000000000000))) ?
        move : (qwords)0;

    // Rebase normal encodings, round the low 45 bits ties-to-even and
    // saturate overflow. A power of two with binary64 spacing 2^-133
    // exposes the gradual result in the low word, including the carry
    // to the first normal. NaNs keep the high quiet payload of s.
    qwords q = (m + ((UINT64_C(1) << 44) - 1) + ((m >> 45) & 1)) >> 45;
    qwords code = __builtin_elementwise_min(q - 896 * 128, (qwords)0x7f80);
    doubles tiny = __builtin_bit_cast(doubles, m) + 0x1p-81;
    code = m < (UINT64_C(897) << 52) ? __builtin_bit_cast(qwords, tiny) : code;
    code = m > UINT64_C(0x7ff0000000000000) ? (m >> 45) & 0x7fff : code;
    return __builtin_convertvector(code | ((u >> 48) & 0x8000), words);
}

void NAME(const uint16_t *restrict a, const uint16_t *restrict b,
          const uint16_t *restrict c, uint16_t *restrict out, size_t n) {
    size_t i = 0;
    for (; n - i >= lanes; i += lanes) {
        words x, y, z;
        memcpy(&x, a + i, sizeof x);
        memcpy(&y, b + i, sizeof y);
        memcpy(&z, c + i, sizeof z);
        words r = block(x, y, z);
        memcpy(out + i, &r, sizeof r);
    }
    if (i < n) {
#ifdef __AVX512F__
        __mmask8 k = (1u << (n - i)) - 1;
        words r = block((words)_mm_maskz_loadu_epi16(k, a + i),
                        (words)_mm_maskz_loadu_epi16(k, b + i),
                        (words)_mm_maskz_loadu_epi16(k, c + i));
        _mm_mask_storeu_epi16(out + i, k, (__m128i)r);
#else
        words x = {a[i]}, y = {b[i]}, z = {c[i]};
        if (n-i >= 2) { x[1] = a[i+1]; y[1] = b[i+1]; z[1] = c[i+1]; }
        if (n-i >= 3) { x[2] = a[i+2]; y[2] = b[i+2]; z[2] = c[i+2]; }
        words r = block(x, y, z);
        out[i] = r[0];
        if (n-i >= 2) out[i+1] = r[1];
        if (n-i >= 3) out[i+2] = r[2];
#endif
    }
}
