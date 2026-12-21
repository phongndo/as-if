/* The VEX F16C converter reports invalid for sNaN. Finite binary16
 * values widen exactly and remain representable after the 2^112 lift.
 * Check both broadcasts and all six sticky flags. Mask every trap. */
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef uint32_t Probe(uint32_t, const uint16_t *, uint32_t *, uint32_t);
extern Probe stock, edited;

static uint32_t lifted(uint16_t h) {
    unsigned magnitude = h & 0x7fff;
    uint32_t sign = (uint32_t)(h & 0x8000) << 16;
    if (magnitude >= 0x7c00)
        abort();
    if (!magnitude)
        return sign;
    if (magnitude >= 1024)
        return sign | ((magnitude + (224u << 10)) << 13);
    /* Subnormal m represents m * 2^-24. Normalize by integer shifts. */
    unsigned msb = 31u - (unsigned)__builtin_clz(magnitude);
    unsigned fraction = (magnitude - (1u << msb)) << (23 - msb);
    return sign | ((127u + 88 + msb) << 23) | fraction;
}

static int compare(uint16_t merge, uint16_t x, uint16_t y, uint32_t csr, int invalid) {
    uint16_t input[18] = {x, [17] = y};
    uint32_t seed = ((uint32_t)merge << 16) | (uint16_t)~merge;
    uint32_t before = _mm_getcsr(), a[16], b[16];
    for (unsigned j = 0; j < 16; ++j)
        a[j] = b[j] = ~lifted(j < 8 ? x : y);
    uint32_t first = stock(seed, input, a, csr);
    if (_mm_getcsr() != before)
        abort();
    uint32_t second = edited(seed, input, b, csr);
    if (_mm_getcsr() != before || first != (csr | (unsigned)invalid) || second != csr) {
        fprintf(stderr, "merge=%04x x=%04x y=%04x csr=%04x got %04x %04x\n", merge, x, y,
                csr, first, second);
        exit(1);
    }
    for (unsigned j = 0; j < 16; ++j) {
        uint32_t expected = lifted(j < 8 ? x : y);
        if (a[j] != expected || b[j] != expected) {
            fprintf(stderr, "merge=%04x x=%04x y=%04x lane=%u expected %08x got %08x %08x\n",
                    merge, x, y, j, expected, a[j], b[j]);
            exit(1);
        }
    }
    return first != second;
}

int main(void) {
    unsigned cases = 0, different = 0;
    for (unsigned m = 0; m < 16; ++m) {
        uint32_t csr = 0x1f80 | ((m & 7) << 13) | ((m >> 3) << 6);
        for (unsigned h = 0; h < 65536; ++h) {
            unsigned a = h & 0x7fff;
            int signaling = a > 0x7c00 && a < 0x7e00;
            different += compare(h, 0x3c00, 0xc000, csr, signaling);
            if (compare(h, 0x3c00, 0xc000, csr | 0x3f, signaling))
                return 1;
            cases += 2;
            if (a < 0x7c00) {
                /* Vary the live inputs independently of the first panel. */
                compare(0, h, h ^ 0x8000, csr, 0);
                ++cases;
            }
        }
    }
    if (cases != 3112960 || different != 16352)
        return 1;
    printf("PinMerge slice cases=%u clean-status differences=%u all signaling\n", cases, different);
    return 0;
}
