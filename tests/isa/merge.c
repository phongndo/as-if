/* Compare both binary32 rewrites with the actual AVX-512 binary64 paths.
 * Source order is significant for NaN bits. No floating expressions in C. */
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

#define VECTOR __attribute__((target("avx512f,avx512vl")))

static VECTOR inline int check(__m256i a, __m256i b, int initial) {
    __m512i x = _mm512_zextsi256_si512(a), y = _mm512_zextsi256_si512(b);
    __m512i u, v, zero = _mm512_setzero_si512();
    __asm__("vcvtps2pd %{sae%},%1,%0" : "=v"(u) : "v"(a));
    __asm__("vcvtps2pd %{sae%},%1,%0" : "=v"(v) : "v"(b));
    if (initial) {
        __asm__("vaddpd %{rn-sae%},%1,%0,%0" : "+v"(u) : "v"(zero));
        __asm__("vaddps %{rn-sae%},%1,%0,%0" : "+v"(x) : "v"(zero));
    }
    __asm__("vaddpd %{rn-sae%},%1,%0,%0" : "+v"(u) : "v"(v));
    __asm__("vaddps %{rn-sae%},%1,%0,%0" : "+v"(x) : "v"(y));
    __m256i wide;
    __asm__("vcvtpd2ps %{rn-sae%},%1,%0" : "=v"(wide) : "v"(u));
    __m256i narrow = _mm512_castsi512_si256(x);
    unsigned mismatches = _mm256_cmpneq_epi32_mask(wide, narrow);
    if (!mismatches) return 0;
    int i = __builtin_ctz(mismatches);
    fprintf(stderr, "initial=%d a=%08x b=%08x wide=%08x narrow=%08x\n",
            initial, (unsigned)((__v8si)a)[i], (unsigned)((__v8si)b)[i],
            (unsigned)((__v8si)wide)[i], (unsigned)((__v8si)narrow)[i]);
    return 1;
}

static VECTOR int sweep(uint64_t blocks, uint32_t stride) {
    __m256i index = _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7);
    __m256i delta = _mm256_setr_epi32(-1, 0, 1, 0, 1, -1, 0, 0);
    uint32_t first = 0;
    for (uint64_t i = 0; i < blocks; ++i, first += stride) {
        __m256i x = _mm256_add_epi32(_mm256_set1_epi32((int)first), index);
        __m256i y = _mm256_add_epi32(_mm256_mullo_epi32(x, _mm256_set1_epi32(1664525)),
                                     _mm256_set1_epi32(1013904223));
        /* Each group of eight has the same sign and exponent. Probe the
         * half-ulp addition boundary, with the sign of the first operand. */
        uint32_t e = first >> 23 & 255;
        uint32_t half = e > 24 ? (e-24) << 23 : e >= 2 ? 1u << (e-2) : 0;
        __m256i z = _mm256_add_epi32(
            _mm256_set1_epi32((int)((first & 0x80000000) | half)), delta);
        if (check(x, y, 0) || check(x, y, 1) || check(x, z, 0) || check(x, z, 1))
            return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
    int all = argc == 2 && !strcmp(argv[1], "--all");
    if (argc != 1 && !all) return 2;
    if (!__builtin_cpu_supports("avx512f") || !__builtin_cpu_supports("avx512vl")) {
        puts("merge: skipped (requires AVX-512 F/VL)");
        return 0;
    }
    uint64_t groups = UINT64_C(1) << (all ? 29 : 19);
    unsigned old = _mm_getcsr(), mode = 0x7f80;
    _mm_setcsr(mode);
    int failed = sweep(groups, all ? 8 : 8*65537u);
    unsigned after = _mm_getcsr();
    _mm_setcsr(old);
    if (failed || after != mode) return 1;
    printf("merge: %" PRIu64 " left operands × 2 partners × with/without initial +0.0\n",
           groups*8);
    return 0;
}
