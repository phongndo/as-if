#ifndef ASIF_SCALE_VECTORS_H
#define ASIF_SCALE_VECTORS_H
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

// Same indexing in the Vulkan shader probe. The final row exercises a
// partial workgroup. Include every finite exponent, both signs, and the
// 0x3e800005 / 2^127 double-rounding witness.
enum { scale_shifts = 280, scale_fracs = 12,
       vector_count = 510 * scale_fracs * scale_shifts + 1 };

static uint32_t vector_word(uint32_t i) {
    const uint32_t frac[scale_fracs] = {0, 1, 2, 3, 5, 11, 0x3fffff, 0x400000,
                                        0x400001, 0x7ffffd, 0x7ffffe, 0x7fffff};
    unsigned v = i / scale_shifts;
    unsigned e = v / scale_fracs;
    if (i == vector_count-1) return 0xff7fffffu;
    return ((e + (e >= 255)) << 23) | frac[v % scale_fracs];
}

static uint32_t scaled_word(uint32_t word, int exponent) {
    float x;
    memcpy(&x, &word, sizeof(x));
    x = scalbnf(x, exponent);
    memcpy(&word, &x, sizeof(x));
    return word;
}

static inline uint32_t expected_word(uint32_t i, uint32_t word) {
    return scaled_word(word, -(int)(i % scale_shifts));
}
#endif
