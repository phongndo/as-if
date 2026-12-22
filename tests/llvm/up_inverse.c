/* Compare optimized source loops with a native vector instruction
 * reference and reject a deliberately wrong rounding immediate. */
#include <fenv.h>
#include <immintrin.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef void kernel(const float *, float *, size_t);
kernel staged_baseline, stock_map, late_map, gcc_map, mutant_map;
kernel stock_normalize, late_normalize, gcc_normalize;
kernel stock_force, late_force, gcc_force;
kernel stock_chain, late_chain, gcc_chain;

enum { BLOCK = 4096, PAD = 32 };

static uint32_t bits(const float *p) {
    uint32_t u;
    memcpy(&u, p, sizeof u);
    return u;
}

static void compare(const char *arm, kernel f, const float *x, const float *ref, size_t n,
                    size_t count, unsigned shift) {
    float dst[3 * BLOCK + 2 * PAD];
    memset(dst, 0xad, (count + 2 * PAD) * sizeof(float));
    float *out = dst + PAD + shift;
    f(x, out, n);
    if (bits(out - 1) != 0xadadadad || bits(out + count) != 0xadadadad) {
        fprintf(stderr, "%s output boundary n=%zu\n", arm, n);
        exit(1);
    }
    if (memcmp(out, ref, count * sizeof(float))) {
        for (size_t i = 0; i < count; i++) {
            if (bits(out + i) != bits(ref + i)) {
                fprintf(stderr, "%s n=%zu i=%zu x=%08x got=%08x expected=%08x\n", arm, n, i,
                        n ? bits(x + i % n) : 0, bits(out + i), bits(ref + i));
                exit(1);
            }
        }
    }
}

static void words(int full) {
    /* Every class that the fixup table tells apart. The sample below has no zero of
     * either sign and no infinity. */
    static const uint32_t special[] = {0,          0x80000000, 0x7f800000, 0xff800000,
                                       0x7fc12345, 0xffc12345, 0x7f800001, 0xff812345,
                                       1,          0x007fffff, 0x80000001, 0x3f800000,
                                       0xbf800000, 0x00800000, 0x7f7fffff, 0x40800000};
    _Alignas(64) float x[BLOCK], ref[BLOCK];
    uint64_t stop = UINT64_C(1) << (full ? 32 : 21);
    for (uint64_t base = 0; base < stop; base += BLOCK) {
        for (int j = 0; j < BLOCK; j++) {
            uint32_t u = (uint32_t)(base + j) * 0x9e3779b1u + 0x407fffffu;
            memcpy(x + j, &u, sizeof u);
        }
        if (!full && !base)
            memcpy(x, special, sizeof special);
        staged_baseline(x, ref, BLOCK);
        compare("stock", stock_map, x, ref, BLOCK, BLOCK, 0);
        compare("gcc", gcc_map, x, ref, BLOCK, BLOCK, 0);
        compare("late", late_map, x, ref, BLOCK, BLOCK, 0);
    }
    printf("permuted=%" PRIu64 " native comparison passed\n", stop);
}

static void controls(void) {
    _Alignas(64) float source[4 * BLOCK + PAD], ref[3 * BLOCK], out[BLOCK];
    for (int j = 0; j < 16; j++) {
        uint32_t word = 0x407fffff;
        memcpy(source + j, &word, sizeof word);
    }
    staged_baseline(source, ref, 16);
    mutant_map(source, out, 16);
    if (bits(ref) != 0x3f000001 || bits(out) != 0x3f000000) {
        fprintf(stderr, "rounding mutation not observed %08x %08x\n", bits(ref), bits(out));
        exit(1);
    }
    uint32_t state = 0xc001d00d;
    for (size_t j = 0; j < 4 * BLOCK + PAD; j++) {
        state = state * 1664525u + 1013904223u;
        uint32_t w = (state & 0x80ffffff) | (((state >> 25) + 48) << 23);
        if (j % 53 == 0)
            w &= 0x807fffff;
        memcpy(source + j, &w, sizeof w);
    }
    for (unsigned shift = 0; shift < 16; shift++) {
        const float *x = source + shift;
        for (size_t n = 0; n <= 259; n++) {
            stock_map(x, ref, n);
            compare("map", late_map, x, ref, n, n, 15 - shift);
            compare("gcc map", gcc_map, x, ref, n, n, 15 - shift);
            stock_chain(x, ref, n);
            compare("chain", late_chain, x, ref, n, 1, 15 - shift);
            compare("gcc chain", gcc_chain, x, ref, n, 1, 15 - shift);
            stock_normalize(x, ref, n);
            compare("normalize", late_normalize, x, ref, n, 3 * n, 15 - shift);
            compare("gcc normalize", gcc_normalize, x, ref, n, 3 * n, 15 - shift);
            stock_force(x, ref, n);
            compare("force", late_force, x, ref, n, 3 * n, 15 - shift);
            compare("gcc force", gcc_force, x, ref, n, 3 * n, 15 - shift);
        }
    }
    puts("tails, misalignment, surrounding operations and mutation passed");
}

int main(int argc, char **argv) {
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--full")))
        return 2;
    if (fegetround() != FE_TONEAREST || (_mm_getcsr() & 0xffc0) != 0x1f80)
        return 3;
    controls();
    words(argc == 2);
    return 0;
}
