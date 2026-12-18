#include "../kernels/vectors.h"
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>

extern void observe_row(const uint32_t *, uint16_t *, size_t, uint64_t *, uint64_t);

int main(void) {
    if (!__builtin_cpu_supports("avx512f") || !__builtin_cpu_supports("avx512bw") ||
        !__builtin_cpu_supports("avx512bf16") || !__builtin_cpu_supports("bmi2")) {
        puts("skip");
        return 0;
    }
    uint32_t src[161];
    uint16_t dst[161];
    uint64_t seed = UINT64_C(0xc001d00ddeadbeef);
    const uint32_t saved = _mm_getcsr();
    for (size_t n = 0; n <= 160; ++n) {
        for (unsigned pattern = 0; pattern < 4; ++pattern) {
            seed = seed * UINT64_C(6364136223846793005) + 1;
            uint64_t out[57] = {0};
            uint32_t mode = 0x1f80 | (seed & 0xe07f);
            printf("%zu %" PRIu64 " %u", n, seed, mode);
            for (size_t i = 0; i < n; ++i) {
                uint32_t v = (uint32_t)seed + (uint32_t)i * 0x9e3779b9u;
                if (pattern == 0) v = (v & 0x807fffff) | 0x40000000;
                if (pattern == 1) v = i < 64 ? 0x7f800001 : (i & 1 ? 0 : 0x807fffff);
                if (pattern == 2) v = vector_word(v % vector_count);
                if (pattern == 3) v = i % 3 == 1 ? (v & 0x807fffff) : v;
                src[i] = v;
                printf(" %u", v);
            }
            _mm_setcsr(mode);
            observe_row(src, dst, n, out, seed);
            _mm_setcsr(saved);
            out[1] -= (uintptr_t)src;
            out[2] -= (uintptr_t)dst;
            for (unsigned i = 0; i < 57; ++i) printf(" %" PRIu64, out[i]);
            for (size_t i = 0; i < n; ++i) printf(" %u", dst[i]);
            putchar('\n');
        }
    }
    return ferror(stdout);
}
