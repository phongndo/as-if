/* Independent comparisons to host RN binary32, one operation per kernel.
 * The shader's NaN contract is a specific canonical word. */
#ifndef AS_IF_RN32_VECTORS_H
#define AS_IF_RN32_VECTORS_H

#include <fenv.h>
#include <math.h>
#include <stdint.h>
#include <string.h>

#define AS_IF_WORD_INTERVAL
enum { vector_count = 1 << 20 };

static uint32_t vector_word(uint32_t i) {
    static const uint32_t edges[] = {
        0, 1, 2, 3, 0x1fffff, 0x200000, 0x200001, 0x3fffff, 0x400000, 0x400001,
        0x7ffffd, 0x7ffffe, 0x7fffff,
    };
    uint32_t j = i >> 9;
    uint32_t frac = j < sizeof(edges)/sizeof(*edges) ? edges[j] : (j * 2654435761u & 0x7fffffu);
    return (i << 23) | frac;
}

static uint32_t expected_word(uint32_t i, uint32_t x) {
    (void)i;
    uint32_t mag = x & 0x7fffffffu;
    if (mag > 0x7f800000u) return 0x7fc00000u;
    float a, b;
    memcpy(&a, &x, sizeof(a));
#if defined(RN_SQRT)
    if (x > 0x80000000u) return 0x7fc00000u;
    b = sqrtf(a);
#elif defined(RN_RECIPROCAL)
    b = 1.0f / a;
#else
#error Select RN_SQRT or RN_RECIPROCAL
#endif
    uint32_t result;
    memcpy(&result, &b, sizeof(b));
    return result;
}
#endif
