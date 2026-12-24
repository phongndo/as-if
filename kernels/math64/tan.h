/* tan(x) rounded once to binary64. */
#ifndef ASIF_MATH64_TAN_H
#define ASIF_MATH64_TAN_H

#include "tan_core.h"
#include "trig_reduce.h"

/* The code nearest to |tan(x)|, which is c or c + 1, for the number x >= 2^-27 with the code u. The
 * value is never the midpoint between them. It is below 2^64, and the midpoint has fewer than 2^11
 * bits after the point. The mask also keeps a wrong c from asking for more. */
static inline __attribute__((noinline)) uint64_t asif_m64_tan_near(uint64_t u, uint64_t c) {
    uint32_t e = (uint32_t)(u >> 52);
    uint64_t m = (u & 0xfffffffffffff) | 0x10000000000000;
    asif_m64_point z = asif_m64_mid(c);
    uint32_t side = asif_m64_tan_above(m, e > 1022 ? e - 1022 : 0, e > 1022 ? 0 : 1022 - e,
                                       z.m >> 10, (uint32_t)(0 - z.e) & 2047);
    return c + side;
}

static inline double as_if_tan_cr(double x) {
    uint64_t w = asif_m64_d2u(x);
    uint64_t u = w & 0x7fffffffffffffff;
    if (u >= 0x7ff0000000000000) return x - x;
    /* Below 2^-27 the cubic term is less than half a unit in the last place. */
    if (u < 0x3e40000000000000) return x;
    asif_m64_angle t = asif_m64_quarter_turns(0, u);
    /* In an odd quarter turn the angle has the other direction. */
    uint64_t sign = (w ^ (uint64_t)t.q << 63) & 0x8000000000000000;
    asif_m64_guess r = asif_m64_tan_guess(t.r.hi, t.r.lo, t.j);
    if (r.sure != 0) return asif_m64_u2d(sign | r.c);
    uint64_t c = asif_m64_tan_near(u, r.c);
    return asif_m64_u2d(sign | c);
}

#endif
