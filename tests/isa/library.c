#define _GNU_SOURCE
#include "../kernels/ggml_text.h"
#include <immintrin.h>
#include <inttypes.h>

extern void observe_row(uint64_t, float *, uint64_t, const void *, uint64_t *, const void *);

int main(int argc, char **argv) {
    if (argc == 3 && !strcmp(argv[1], "--text") && !strcmp(argv[2], "ggml_vec_dot_bf16"))
        return dump_ggml_dot();
    if (argc != 1) return 2;
    if (!__builtin_cpu_supports("avx512bf16") || !__builtin_cpu_supports("avx512f") ||
        !__builtin_cpu_supports("avx512dq")) {
        puts("skip");
        return 0;
    }
    const unsigned lengths[] = {64, 128, 192, 576, 1536};
    uint16_t data[2*1536], before[2*1536];
    uint64_t seed = UINT64_C(0x89128305124df211);
    const unsigned saved = _mm_getcsr();
    unsigned changed = 0;
    for (unsigned i = 0; i < 40; ++i) {
        unsigned k = lengths[i/8], pattern = i%8;
        for (unsigned j = 0; j < 2*k; ++j) {
            seed = seed * UINT64_C(6364136223846793005) + 1;
            uint16_t x = seed >> 48;
            switch (pattern) {
            case 0: x = (x & 0x83ff) | 0x3c00; break;
            case 1: x = (x & 0x807f) | (j % 2 ? 0x1f80 : 0x2000); break;
            case 2: x = j % 31 ? 0x3f80 : (x & 0x807f) | 0x7f80; break;
            case 3: x = x & 0x807f; break;
            case 4: x = x | 0x7f80; break;
            case 5: x = 0x7f7f; break;
            case 6: x = j == 2 ? 0x7fc2 : (j == 0 ? 0x7fc1 : 0); break;
            }
            data[j] = x;
        }
        memcpy(before, data, 2*k*sizeof *data);
        uint64_t state[17+18*8+4] = {0};
        unsigned mode = 0x1f80 | (seed & 63);
        float dst = 1.0f;
        _mm_setcsr(mode);
        observe_row((seed & 0xffffffff00000000ULL) | k, &dst, seed, data, state, data+k);
        _mm_setcsr(saved);
        if (memcmp(before, data, 2*k*sizeof *data)) return 3;
        changed += state[16] != mode;
        state[16] &= ~UINT64_C(63);
        memcpy(state+162, &dst, 4);
        printf("%u %" PRIu64 " %u", k, seed, mode);
        for (unsigned j = 0; j < 2*k; ++j) printf(" %u", before[j]);
        for (size_t j = 0; j < sizeof state / sizeof *state; ++j) printf(" %" PRIu64, state[j]);
        putchar('\n');
    }
    fprintf(stderr, "ggml_vec_dot_bf16: status flags changed on %u/40 calls\n", changed);
    return ferror(stdout);
}
