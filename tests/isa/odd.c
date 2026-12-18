/* Expose the hardware inputs and both directed results separately from
 * the compiled row. The Lean consumer also checks a C integer oracle. */
#include <immintrin.h>
#include <stdio.h>
#include "../llvm/odd_oracle.h"

typedef void row(const uint16_t *, const uint16_t *, const uint16_t *, uint16_t *, size_t);
extern row opt_half_fma, opt_bfloat_fma;

static uint32_t state = 0xcc9414b7;
static uint16_t next(void) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return (uint16_t)state;
}

static __m512 widen(int bf, const uint16_t *x) {
    __m256i u = _mm256_loadu_si256((const __m256i *)x);
    return bf ? _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_cvtepu16_epi32(u), 16))
              : _mm512_cvtph_ps(u);
}

static void sample(int bf, unsigned batch) {
    uint16_t a[16], b[16], c[16], out[16];
    uint32_t wa[16], wb[16], wc[16], down[16], up[16];
    unsigned one = bf ? 0x3f80 : 0x3c00, inf = bf ? 0x7f80 : 0x7c00;
    uint16_t edge[16] = {0, 0x8000, 1, 0x8001, inf, inf + 0x8000, inf + 1, 0xffff,
                         one, one + 0x8000, one + 3, inf - 1, inf + 0x7fff,
                         bf ? 0x3fc0 : 0x6e00, bf ? 0x1780 : 0x0400, bf ? 127 : 1023};
    for (unsigned i = 0; i < 16; ++i) {
        if (batch < 256) {
            a[i] = edge[batch / 16];
            b[i] = edge[batch % 16];
            c[i] = edge[i];
        } else {
            a[i] = next();
            b[i] = next();
            c[i] = next();
            if (i == 0) { b[i] = one; c[i] = a[i] ^ 0x8000; }
            if (i == 1) { a[i] = edge[13]; b[i] = one + 3; }
        }
    }
    __m512 x = widen(bf, a), y = widen(bf, b), z = widen(bf, c);
    __m512 lo = _mm512_fmadd_round_ps(x, y, z, _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC);
    __m512 hi = _mm512_fmadd_round_ps(x, y, z, _MM_FROUND_TO_POS_INF | _MM_FROUND_NO_EXC);
    _mm512_storeu_si512(wa, _mm512_castps_si512(x));
    _mm512_storeu_si512(wb, _mm512_castps_si512(y));
    _mm512_storeu_si512(wc, _mm512_castps_si512(z));
    _mm512_storeu_si512(down, _mm512_castps_si512(lo));
    _mm512_storeu_si512(up, _mm512_castps_si512(hi));
    (bf ? opt_bfloat_fma : opt_half_fma)(a, b, c, out, 16);
    for (unsigned i = 0; i < 16; ++i)
        printf("%d %u %u %u %u %u %u %u %u %u %u\n", bf, a[i], b[i], c[i],
               wa[i], wb[i], wc[i], down[i], up[i], out[i], exact_fma(bf, a[i], b[i], c[i]));
}

int main(void) {
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) return 2;
    for (int bf = 0; bf < 2; ++bf)
        for (unsigned i = 0; i < 512; ++i) sample(bf, i);
}
