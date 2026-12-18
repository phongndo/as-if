#include "../kernels/dot_text.h"
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

typedef void observer(const void *, const void *, size_t, uint64_t *, uint64_t);
extern observer observe_tile, observe_narrow;

int main(int argc, char **argv) {
    if (argc == 3 && !strcmp(argv[1], "--text")) return dump_dot_tile(argv[2]);
    if (argc != 1) return 2;
    if (!__builtin_cpu_supports("avx512bf16") || !__builtin_cpu_supports("avx512f") ||
        !__builtin_cpu_supports("avx512dq")) {
        puts("skip");
        return 0;
    }
    const size_t lengths[] = {64, 128, 192, 576, 1536, 64};
    uint16_t buf[6*1536], before[6*1536];
    uint64_t seed = UINT64_C(0xbb12a62344df9217);
    const unsigned saved = _mm_getcsr();
    for (unsigned i = 0; i < 24; ++i) {
        size_t k = i == 23 ? 128 : lengths[i/4];
        unsigned pattern = i%4;
        for (size_t j = 0; j < 6*k; ++j) {
            seed = seed * UINT64_C(6364136223846793005) + 1;
            uint16_t w = seed >> 48;
            switch (pattern) {
            case 0: w = (w & 0x83ff) | 0x3c00; break;
            case 1: w = (w & 0x807f) | ((j & 1) ? 0x1f80 : 0x2000); break;
            case 2: w = j % 31 ? 0x3f80 : (w & 0x807f) | 0x7f80; break;
            }
            /* Isolate the R9 base, both halves of the last left row. */
            if (i == 20) w = j < 3*k ? 0 : 0x3f80;
            /* Merging -0 with -0 needs the initial +0. */
            if (i == 21) w = j < 4*k ? 0x8080 : 0x3f00;
            /* Distinct signaling and quiet NaNs in the two trees. */
            if (i == 22) w = j >= 4*k ? 0 : j%k == 0 ? 0xff81 : j%k == 32 ? 0x7fc2 : 0;
            /* 2^24, 1, -2^24: a single chain would lose the 1. */
            if (i == 23) w = j%k == 0 ? 0x4580 : j%k == 32 ? 0x3f80 :
                             j%k == 64 ? (j < 4*k ? 0xc580 : 0x4580) : 0;
            buf[j] = w;
        }
        memcpy(before, buf, 6*k*sizeof *buf);
        unsigned mode = 0x1f80 | (pattern << 13) | (seed & 63);
        printf("%zu %" PRIu64 " %u", k, seed, mode);
        for (size_t j = 0; j < 6*k; ++j) printf(" %u", (unsigned)before[j]);
        for (unsigned narrow = 0; narrow < 2; ++narrow) {
            uint64_t out[17+22*8+2] = {0};
            _mm_setcsr(mode);
            (narrow ? observe_narrow : observe_tile)(buf, buf + 4*k, k, out, seed);
            _mm_setcsr(saved);
            if (memcmp(before, buf, 6*k*sizeof *buf)) return 2;
            const unsigned pointers[] = {1, 5, 6, 7, 8, 9};
            for (size_t j = 0; j < sizeof pointers / sizeof *pointers; ++j)
                out[pointers[j]] -= (uintptr_t)buf;
            for (size_t j = 0; j < sizeof out / sizeof *out; ++j) printf(" %" PRIu64, out[j]);
        }
        putchar('\n');
    }
    return ferror(stdout);
}
