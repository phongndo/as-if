#ifndef AS_IF_VECTORS_H
#define AS_IF_VECTORS_H

#include <stdint.h>

/* Independent oracle: compare the discarded field directly to halfway. */
static inline uint32_t expected_bf16(uint32_t word) {
    const uint32_t hi = word >> 16, lo = word & 0xffff;
    if (((word >> 23) & 255) == 255 && (word & 0x7fffff) != 0)
        return hi | 0x40;
    return hi + (lo > 0x8000 || (lo == 0x8000 && (hi & 1)));
}

/* Every retained half at six boundaries, plus a partial last workgroup. */
enum { vector_count = 6 * 65536 + 1 };

static inline uint32_t vector_word(uint32_t i) {
    static const uint32_t lows[] = {0, 1, 0x7fff, 0x8000, 0x8001, 0xffff};
    if (i == vector_count - 1) return 0x00010000;
    return ((i / 6) << 16) | lows[i % 6];
}

#endif
