#include "../kernels/fixed_text.h"
#include <inttypes.h>

extern void observe_fixed(const void *, const void *, size_t, uint64_t *, uint64_t, fixed_fn *);

int main(int argc, char **argv) {
    if (argc == 3 && !strcmp(argv[1], "--text")) return dump_fixed_tile(argv[2]);
    if (argc != 1) return 2;
    if (!__builtin_cpu_supports("avx512bf16") || !__builtin_cpu_supports("avx512f") ||
        !__builtin_cpu_supports("avx512dq")) {
        puts("skip");
        return 0;
    }
    uint16_t buf[13*1536], before[13*1536];
    uint64_t seed = UINT64_C(0xcbbb9d5dc1059ed8);
    const unsigned saved = _mm_getcsr();
    for (size_t i = 0; i < sizeof fixed_tiles / sizeof *fixed_tiles; ++i) {
        const struct fixed_tile *d = fixed_tiles+i;
        const size_t k = d->k, count = (d->m + d->n)*k;
        if (!k || count > sizeof buf / sizeof *buf) return 2;
        for (unsigned pattern = 0; pattern < 8; ++pattern) {
            for (size_t j = 0; j < count; ++j) {
                seed = seed * UINT64_C(6364136223846793005) + 1;
                uint16_t w = seed >> 48;
                int left = j < d->m*k;
                switch (pattern) {
                case 0: w = (w & 0x83ff) | 0x3c00; break;
                case 1: w = (w & 0x807f) | ((j & 1) ? 0x1f80 : 0x2000); break;
                case 2: w = j % 31 ? 0x3f80 : (w & 0x807f) | 0x7f80; break;
                case 3: break;
                /* A unique power of two per output, only in the last word. */
                case 4: w = j%k != k-1 ? 0 : 0x3f80 + 128*(left ? j/k : 12*(j/k-d->m)); break;
                case 5: w = left ? 0x8080 : 0x3f00; break;
                case 6: w = !left ? 0 : j%k == 0 ? 0xff81 : j%k == 32 ? 0x7fc2 : 0; break;
                /* The first tree cancels 2^24 and -2^24. Combining the two
                 * groups before the tree would first lose the 1 at a tie. */
                case 7: w = j%k == 0 ? 0x4580 : j%k == 16 ? (left ? 0xc580 : 0x4580) :
                            j%k == 32 ? 0x3f80 : 0; break;
                }
                buf[j] = w;
            }
            memcpy(before, buf, count*sizeof *buf);
            unsigned mode = 0x1f80 | ((pattern%4) << 13) | (seed & 63);
            uint64_t out[17+32*8+2] = {0};
            _mm_setcsr(mode);
            observe_fixed(buf, buf + d->m*k, k, out, seed, d->fn);
            _mm_setcsr(saved);
            if (memcmp(before, buf, count*sizeof *buf)) return 2;
            out[5] -= (uintptr_t)buf;
            out[6] -= (uintptr_t)buf;
            printf("%zu %zu %zu %u %" PRIu64 " %u", d->m, d->n, k, pattern, seed, mode);
            for (size_t j = 0; j < count; ++j) printf(" %u", (unsigned)before[j]);
            for (size_t j = 0; j < sizeof out / sizeof *out; ++j) printf(" %" PRIu64, out[j]);
            putchar('\n');
        }
    }
    return ferror(stdout);
}
