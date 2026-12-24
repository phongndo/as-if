/* The rounding of a positive double-double with a relative error of at most 9/10 * 2^-bits, or the two
 * neighbors around it, for 56 <= bits <= 100. This is asif_m64_sine_round for these error bounds and
 * also for subnormal results. */
#ifndef ASIF_MATH64_DD_ROUND_H
#define ASIF_MATH64_DD_ROUND_H

#include "round.h"

/* The code nearest to a number that differs from 2^k * (p.hi + p.lo) by that part of it, for
 * 56 <= bits <= 100, |p.lo| <= 2^-15 p.hi and a result below 2^1024 * (1 - 2^-54). */
static inline __attribute__((noinline)) asif_m64_guess asif_m64_dd_code(asif_m64_dd p, int k,
                                                                      uint32_t bits) {
    asif_m64_dd s = asif_m64_fast_two_sum(p.hi, p.lo);
    asif_m64_fix f = asif_m64_to_fix(s.hi, s.lo);
    unsigned __int128 e = f.v >> bits;
    uint64_t c = asif_m64_nearest(f.v - e, f.e + k);
    uint64_t d = asif_m64_nearest(f.v + e, f.e + k);
    return (asif_m64_guess){c, c == d ? 1 : 0};
}

/* The same for k = 0 and a number from 2^-899 to 2^1000, with a quick test before it. The test needs
 * |p.lo| <= 2^(49-bits) p.hi. */
static inline asif_m64_guess asif_m64_dd_near(asif_m64_dd p, uint32_t bits) {
    double e = p.hi * asif_m64_u2d((uint64_t)(1023 - bits) << 52);
    double u = p.hi + (p.lo + e);
    double d = p.hi + (p.lo - e);
    if (u == d) return (asif_m64_guess){asif_m64_d2u(u), 1};
    return asif_m64_dd_code(p, 0, bits);
}

#endif
