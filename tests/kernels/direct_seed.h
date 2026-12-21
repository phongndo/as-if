// Independent integer test of the relative estimate error on an arbitrary
// positive finite binary32 word. Test a bound of n/d units of 2^-24.
// A positive AVX2 subnormal may be lifted by 2^24 or 2^150.
#pragma once
#include <stdint.h>

static int seed_within(uint32_t x, uint32_t g, unsigned n, unsigned d, int lift) {
    enum { unit = 1 << 23, infinity_word = 0x7f800000 };
    if (!x || x >= infinity_word || g < unit || g >= infinity_word || !d || d > 500 || n > 6144 ||
        (lift && (x >= unit || (lift != 24 && lift != 150))))
        return 0;
    int ex = x < unit ? -149 : (int)(x / unit) - 150;
    int eg = (int)(g / unit) - 150;
    uint32_t a = x < unit ? x : unit + x % unit;
    uint32_t b = unit + g % unit;
    int shift = -ex - lift - 2 * eg - 48;
    // Compare a*b^2*d^2 to (d*2^24 +/- n)^2 * 2^shift.
    // a*b^2 is in [2^46,2^72). These loose guards exclude impossible
    // answers and keep both shifts defined even for arbitrary wrong g.
    if (shift < -4 || shift > 32)
        return 0;
    __uint128_t value = (__uint128_t)a * b * b * d * d;
    __uint128_t center = (__uint128_t)d << 24;
    if (shift < 0) {
        value <<= -shift;
        shift = 0;
    }
    return ((center - n) * (center - n) << shift) <= value &&
           value <= ((center + n) * (center + n) << shift);
}
