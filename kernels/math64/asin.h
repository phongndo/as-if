/* asin(x) rounded once to binary64. */
#ifndef ASIF_MATH64_ASIN_H
#define ASIF_MATH64_ASIN_H

#include "atan_core.h"
#include "trig_side.h"

/* The code nearest to asin(x), which is c or c + 1, for the number x with the code u, from 2^-26
 * to 1. With the midpoint y between them, asin(x) > y if and only if x > sin(y), and both are
 * never equal. The mask bounds the work: a wrong c, as another rounding mode could give, might ask
 * for 2^32 bits. */
static inline __attribute__((noinline)) uint64_t asif_m64_asin_near(uint64_t u, uint64_t c) {
    uint64_t m = (u & 0xfffffffffffff) | 0x10000000000000;
    asif_m64_point z = asif_m64_mid(c);
    uint32_t below = asif_m64_trig_above(0, z.m >> 10, 2, (uint32_t)(-61 - z.e) & 2047, m,
                                         1075 - (uint32_t)(u >> 52));
    return c + 1 - below;
}

static inline double as_if_asin_cr(double x) {
    uint64_t w = asif_m64_d2u(x);
    uint64_t u = w & 0x7fffffffffffffff;
    uint64_t sign = w & 0x8000000000000000;
    if (u >= 0x3ff0000000000000) {
        if (u == 0x3ff0000000000000) return asif_m64_u2d(sign | 0x3ff921fb54442d18);
        return (x - x) / (x - x);
    }
    /* Below 2^-26 the cubic term is less than half a unit in the last place. */
    if (u < 0x3e50000000000000) return x;
    double v = asif_m64_u2d(u);
    asif_m64_dd p = asif_m64_atan_core((asif_m64_dd){v, 0.0}, asif_m64_atan_leg(v), 0);
    asif_m64_guess r = asif_m64_dd_near(p, 67);
    if (r.sure != 0) return asif_m64_u2d(sign | r.c);
    uint64_t c = asif_m64_asin_near(u, r.c);
    return asif_m64_u2d(sign | c);
}

#endif
