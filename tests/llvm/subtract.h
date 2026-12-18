#ifndef AS_IF_SUBTRACT_H
#define AS_IF_SUBTRACT_H

#include "divide_oracle.h"

/* Integer reference for RN(y - x). Align exact integer significands
 * before rounding once. An omitted small term is strictly below 1/4
 * of the larger value's upper spacing. This is below half its lower
 * spacing even at powers of two. A binary64 significand plus 54 shifts
 * and carry fits in u128. */
static inline uint64_t subtract(struct format f, uint64_t y, uint64_t x) {
    uint64_t a = y & (f.sign - 1), b = x & (f.sign - 1);
    uint64_t sy = y & f.sign, sx = (x ^ f.sign) & f.sign;
    if (a > f.inf || b > f.inf || (a == f.inf && b == a && sy != sx))
        return f.inf + (UINT64_C(1) << (f.frac-1));
    if (a == b && sy != sx) return 0;  /* RNE cancellation */
    if (b > a) {
        uint64_t tmp = a; a = b; b = tmp;
        tmp = sy; sy = sx; sx = tmp;
    }
    if (!b || a == f.inf) return sy | a;
    struct normal h = normalize(f, a), l = normalize(f, b);
    unsigned shift = (unsigned)(h.e - l.e);
    if (shift > f.frac + 2) return sy | a;
    __uint128_t top = (__uint128_t)h.m << shift;
    __uint128_t sum = sy == sx ? top + l.m : top - l.m;
    uint64_t high = (uint64_t)(sum >> 64);
    int bit = high ? 127 - __builtin_clzll(high) : 63 - __builtin_clzll((uint64_t)sum);
    int off = bit - (int)f.frac;
    __uint128_t den = 1;
    if (off < 0) sum <<= -off;
    else den <<= off;
    return sy | round_ratio(f, sum, den, l.e + off);
}

#endif
