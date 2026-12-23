/* Products of more than 128 bits, and the integer that a binary64 word holds. */
#ifndef ASIF_MATH64_WIDE_H
#define ASIF_MATH64_WIDE_H

#include "base.h"

/* floor(a * b / 2^64), for all a and b. */
static inline unsigned __int128 asif_m64_mul_high(unsigned __int128 a, uint64_t b) {
    unsigned __int128 low = (unsigned __int128)(uint64_t)a * b;
    return (unsigned __int128)(uint64_t)(a >> 64) * b + (low >> 64);
}

/* m * 2^e. */
typedef struct asif_m64_scaled {
    uint64_t m, e;
} asif_m64_scaled;

/* The positive finite number with the word u is m * 2^(e - 1126), with 2^52 <= m < 2^53. */
static inline asif_m64_scaled asif_m64_normalize(uint64_t u) {
    uint64_t e = u >> 52;
    if (e == 0) {
        uint64_t s = (uint64_t)__builtin_clzll(u) - 11;
        return (asif_m64_scaled){u << s, 52 - s};
    }
    return (asif_m64_scaled){(u & 0x000fffffffffffff) + 0x0010000000000000, e + 51};
}

#endif
