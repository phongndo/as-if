/* The end of exp and exp2: the rounding of b^y from what asif_m64_exp_core returns. */
#ifndef ASIF_MATH64_POWER_ROUND_H
#define ASIF_MATH64_POWER_ROUND_H

#include "ln_side.h"
#include "round.h"

/* The code nearest to b^y, which is the one with the code c or the next one. b is as in
 * asif_m64_ln_side. This does not return if b^y is the midpoint between them. */
static inline double asif_m64_power_near(uint64_t c, double y, uint64_t mb, int eb) {
    asif_m64_point z = asif_m64_mid(c);
    uint64_t u = asif_m64_d2u(y);
    uint32_t e = (uint32_t)(u >> 52) & 0x7ff;
    uint64_t f = u & 0xfffffffffffff;
    uint64_t m = e == 0 ? f : f | 0x10000000000000;
    uint32_t side = asif_m64_ln_side((uint32_t)(u >> 63), m, e == 0 ? 1074 : 1075 - e, mb, eb,
                                     z.m >> 6, z.e + 63);
    return asif_m64_u2d(c + side);
}

/* The same as asif_m64_power_round, for results of any size and close to a midpoint. It stays out
 * of line, which keeps the callers fast. */
static inline __attribute__((noinline)) double asif_m64_power_hard(asif_m64_dd p, int k, double y,
                                                                  uint64_t mb, int eb) {
    asif_m64_dd s = asif_m64_fast_two_sum(p.hi, p.lo);
    asif_m64_fix f = asif_m64_to_fix(s.hi, s.lo);
    uint64_t c = asif_m64_nearest(f.v - 0x480000000000, f.e + k);
    if (c == asif_m64_nearest(f.v + 0x480000000000, f.e + k)) return asif_m64_u2d(c);
    return asif_m64_power_near(c, y, mb, eb);
}

/* b^y rounded, where b^y = 2^k * (p.hi + p.lo) with an error of at most 2^k * 17/2^73. Here p.hi is
 * between 0.99 and 2.01 and |p.lo| <= 7.4e-6. */
static inline double asif_m64_power_round(asif_m64_dd p, int k, double y, uint64_t mb, int eb) {
    double u = p.hi + (p.lo + 0x1.5p-69);
    double d = p.hi + (p.lo - 0x1.5p-69);
    /* The result is a normal number for these k. */
    if (u == d && k >= -1021 && k <= 1022)
        return asif_m64_u2d(asif_m64_d2u(u) + ((uint64_t)(int64_t)k << 52));
    return asif_m64_power_hard(p, k, y, mb, eb);
}

#endif
