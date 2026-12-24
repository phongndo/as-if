/* asin(x)/pi rounded once to binary64. */
#ifndef ASIF_MATH64_ASINPI_H
#define ASIF_MATH64_ASINPI_H

#include "atan_core.h"
#include "trig_side.h"

/* The code nearest to asin(x)/pi, which is c or c + 1, for the number 0 < x < 1 with the code u.
 * With the midpoint y between them, asin(x)/pi > y if and only if x > sin(pi y), and both are
 * never equal. The mask bounds the work: a wrong c, as another rounding mode could give, might ask
 * for 2^32 bits. */
static inline __attribute__((noinline)) uint64_t asif_m64_asinpi_near(uint64_t u, uint64_t c) {
    uint32_t e = (uint32_t)(u >> 52);
    uint64_t f = u & 0xfffffffffffff;
    uint64_t m = e == 0 ? f : f | 0x10000000000000;
    asif_m64_point z = asif_m64_mid(c);
    uint32_t below = asif_m64_sinpi_above(0, z.m >> 10, (uint32_t)(-10 - z.e) & 2047, m,
                                          e == 0 ? 1074 : 1075 - e);
    return c + 1 - below;
}

static inline double as_if_asinpi_cr(double x) {
    uint64_t w = asif_m64_d2u(x);
    uint64_t u = w & 0x7fffffffffffffff;
    uint64_t sign = w & 0x8000000000000000;
    if (u >= 0x3ff0000000000000) {
        if (u == 0x3ff0000000000000) return asif_m64_u2d(sign | 0x3fe0000000000000);
        return (x - x) / (x - x);
    }
    if (u == 0) return x;
    double v = asif_m64_u2d(u);
    asif_m64_guess r =
        u < 0x3db0000000000000
            ? asif_m64_atanpi_tiny(u)
            : asif_m64_dd_near(asif_m64_atan_half_turns(asif_m64_atan_core(
                                   (asif_m64_dd){v, 0.0}, asif_m64_atan_leg(v), 0)), 67);
    if (r.sure != 0) return asif_m64_u2d(sign | r.c);
    uint64_t c = asif_m64_asinpi_near(u, r.c);
    return asif_m64_u2d(sign | c);
}

#endif
