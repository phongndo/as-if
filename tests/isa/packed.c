#include "../kernels/vectors.h"
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

extern void observe_row(const void *, void *, size_t, uint64_t *, uint64_t);

int main(void) {
    if (!__builtin_cpu_supports("avx512f") || !__builtin_cpu_supports("avx512bw") ||
        !__builtin_cpu_supports("avx512bf16") || !__builtin_cpu_supports("bmi2")) {
        puts("skip");
        return 0;
    }
    /* Addresses are offsets in the same byte array as in Packed.lean.
     * Run disjoint, exactly in place, and three bytes earlier. */
    enum { base = 65 };
    const size_t layouts[] = {769, base, base-3};
    uint8_t data[1152], before[sizeof data];
    uint64_t seed = UINT64_C(0xc001d00ddeadbeef);
    const uint32_t saved = _mm_getcsr();
    for (size_t n = 0; n <= 160; ++n) {
        for (unsigned pattern = 0; pattern < 4; ++pattern) {
            seed = seed * UINT64_C(6364136223846793005) + 1;
            memset(before, 0xa5, sizeof before);
            uint32_t mode = 0x1f80 | (seed & 0xe07f);
            for (size_t i = 0; i < n; ++i) {
                uint32_t v = (uint32_t)seed + (uint32_t)i * 0x9e3779b9u;
                if (pattern == 0) v = (v & 0x807fffff) | 0x40000000;
                if (pattern == 1) v = i < 64 ? 0x7f800001 : (i & 1 ? 0 : 0x807fffff);
                if (pattern == 2) v = vector_word(v % vector_count);
                if (pattern == 3) v = i % 3 == 1 ? (v & 0x807fffff) : v;
                memcpy(before+base+4*i, &v, sizeof v);
            }
            for (unsigned l = 0; l < sizeof layouts / sizeof *layouts; ++l) {
                size_t dst = layouts[l], end = dst+2*n;
                uint64_t out[59] = {0};
                memcpy(data, before, sizeof data);
                _mm_setcsr(mode);
                observe_row(data+base, data+dst, n, out, seed);
                _mm_setcsr(saved);
                if (memcmp(data, before, dst) || memcmp(data+end, before+end, sizeof data-end))
                    return 2;
                out[1] -= (uintptr_t)data;
                out[2] -= (uintptr_t)data;
                printf("%zu %" PRIu64 " %u %zu", n, seed, mode, dst);
                for (size_t i = 0; i < n; ++i) {
                    uint32_t w;
                    memcpy(&w, before+base+4*i, sizeof w);
                    printf(" %u", w);
                }
                for (unsigned i = 0; i < 59; ++i) printf(" %" PRIu64, out[i]);
                for (size_t i = 0; i < n; ++i) {
                    uint16_t w;
                    memcpy(&w, data+dst+2*i, sizeof w);
                    printf(" %u", (unsigned)w);
                }
                putchar('\n');
            }
        }
    }
    return ferror(stdout);
}
