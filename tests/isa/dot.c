/* Observe a BF16 dot step, an addition and the final merge separately.
 * Explicit source positions matter when more than one input is a NaN. */
#include <immintrin.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

static uint32_t random_word(void) {
    static uint64_t x = UINT64_C(0x67162ed81a6ac385);
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    return (uint32_t)(x * UINT64_C(0x2545f4914f6cdd1d) >> 32);
}

#define TARGET __attribute__((target("avx512f,avx512bf16"), noinline))
static TARGET void observe(uint32_t c, uint32_t a, uint32_t b) {
    __m512i x = _mm512_set1_epi32((int)a), y = _mm512_set1_epi32((int)b);
    __m512i z = _mm512_set1_epi32((int)c);
    __m512i sum, narrow, wideX, wideY, wideSum, wide0 = _mm512_setzero_si512();
    __m256i lo = _mm512_castsi512_si256(x), hi = _mm512_castsi512_si256(y), result;
    __asm__ volatile ("vdpbf16ps %2,%1,%0" : "+v"(z) : "v"(x), "v"(y));
    __asm__ volatile ("vaddps %{rn-sae%},%2,%1,%0" : "=v"(sum) : "v"(x), "v"(y));
    __asm__ volatile ("vaddps %{rn-sae%},%2,%1,%0" : "=v"(narrow) : "v"(x), "v"(wide0));
    __asm__ volatile ("vaddps %{rn-sae%},%1,%0,%0" : "+v"(narrow) : "v"(y));
    __asm__ volatile ("vcvtps2pd %{sae%},%1,%0" : "=v"(wideX) : "v"(lo));
    __asm__ volatile ("vcvtps2pd %{sae%},%1,%0" : "=v"(wideY) : "v"(hi));
    __asm__ volatile ("vaddpd %{rn-sae%},%2,%1,%0" : "=v"(wideSum) : "v"(wideX), "v"(wide0));
    __asm__ volatile ("vaddpd %{rn-sae%},%1,%0,%0" : "+v"(wideSum) : "v"(wideY));
    __asm__ volatile ("vcvtpd2ps %{rn-sae%},%1,%0" : "=v"(result) : "v"(wideSum));
    printf("%u %u %u %u %u %" PRIu64 " %" PRIu64 " %u %u\n", c, a, b,
           (uint32_t)z[0], (uint32_t)sum[0], (uint64_t)wideX[0], (uint64_t)wideSum[0],
           (uint32_t)result[0], (uint32_t)narrow[0]);
}

int main(void) {
    if (!__builtin_cpu_supports("avx512bf16") || !__builtin_cpu_supports("avx512f")) {
        puts("skip");
        return 0;
    }
    uint32_t saved = _mm_getcsr();
    static const uint32_t edge[] = {
        0, 0x80000000, 1, 0x807fffff, 0x00800000, 0x80800000, 0x3f800000, 0x3f803f80,
        0xbf80bf80, 0x00003f00, 0x7f7f7f7f, 0x7f800000, 0xff800000, 0x7f810001, 0x7fc3ff87, ~0u,
    };
    for (unsigned i = 0; i < 16384; ++i) {
        uint32_t c = random_word(), a = random_word(), b = random_word();
        if (i < 4096) {
            c = edge[i >> 8];
            a = edge[i >> 4 & 15];
            b = edge[i & 15];
        } else if (i < 6144) {
            /* Close to the two sides of underflow, with cancellation. */
            c = 0x00800000 + (c & 0xffff);
            a = 0x80800000 | (a & 0x007fffff);
            b = 0x3f800000 | (b & 0xffff);
        } else if (i < 8192) {
            c = 0;
            a = (a & 0x807f807f) | 0x00800080;
            b = (b & 0x807f807f) | 0x3f003f00;
        }
        uint32_t mode = 0x1f80 | ((i & 3) << 13) | ((i >> 2) & 63);
        _mm_setcsr(mode);
        observe(c, a, b);
        if (_mm_getcsr() != mode) return 1;
    }
    _mm_setcsr(saved);
    return ferror(stdout);
}
