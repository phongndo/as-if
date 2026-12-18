#define _POSIX_C_SOURCE 200809L
#include "clock.h"
#include "../experiments/root/filters.h"
#include <immintrin.h>

static uint64_t next(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}

/* Uniform significands, a uniformly chosen binade [1,2) or [2,4)
 * for x and [1,2) for y. Near inputs straddle an adjacent product. */
#define HARNESS(w, type, bits, p, unit)                                           \
void inputs##w(type *x, type *y, size_t n, unsigned seed, int near) {             \
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) abort();                               \
    uint64_t state = UINT64_C(0xd1b54a32d192ed03) ^ seed;                        \
    for (size_t i = 0; i < n; ++i) {                                            \
        uint64_t a = next(&state), b = next(&state);                             \
        bits threshold = (unit) + (b >> (64-(p)));                               \
        bits word = (unit) + (a >> (63-(p)));                                    \
        y[i] = __builtin_bit_cast(type, threshold);                               \
        if (near) {                                                             \
            type prev = __builtin_bit_cast(type, (bits)(threshold-1));           \
            word = __builtin_bit_cast(bits, y[i]*prev) + (bits)(a % 3) - 1;      \
        }                                                                       \
        x[i] = __builtin_bit_cast(type, word);                                   \
    }                                                                           \
}                                                                               \
uint64_t measure##w(filter##w *fn, const type *x, const type *y, uint8_t *dest,   \
                    size_t n, size_t reps) {                                    \
    uint64_t start = ns();                                                       \
    for (size_t i = 0; i < reps; ++i) fn(x, y, dest, n);                          \
    return ns() - start;                                                         \
}

HARNESS(32, float, uint32_t, 23, UINT32_C(0x3f800000))
HARNESS(64, double, uint64_t, 52, UINT64_C(0x3ff0000000000000))
