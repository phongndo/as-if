/* acos(x)/pi rounded once to binary64. */
#ifndef ASIF_MATH64_ACOSPI_H
#define ASIF_MATH64_ACOSPI_H

#include "atan_core.h"
#include "trig_side.h"

/* The code nearest to acos(x)/pi, or to acos(-x)/pi with `left`, which is c or c + 1, for the
 * number x with the code u, from 2^-55 to 1. The midpoint y between them is below 1/2, or above it
 * with `left`. So the value is above y if and only if x < cos(pi y), or x > cos(pi (1 - y)) with
 * `left`. Both are never equal. The mask bounds the work: a wrong c, as another rounding mode
 * could give, might ask for 2^32 bits. */
static inline __attribute__((noinline)) uint64_t asif_m64_acospi_near(uint64_t u, uint32_t left,
                                                                      uint64_t c) {
    uint64_t m = (u & 0xfffffffffffff) | 0x10000000000000;
    asif_m64_point z = asif_m64_mid(c);
    /* Above 1/2 the midpoint has the unit 2^-54. */
    uint64_t y = left != 0 ? 0x40000000000000 - (z.m >> 10) : z.m >> 10;
    uint32_t side = asif_m64_sinpi_above(1, y, (uint32_t)(-10 - z.e) & 2047, m,
                                         1075 - (uint32_t)(u >> 52));
    return c + (side ^ left);
}

static inline double as_if_acospi_cr(double x) {
    uint64_t w = asif_m64_d2u(x);
    uint64_t u = w & 0x7fffffffffffffff;
    uint32_t left = (uint32_t)(w >> 63);
    if (u >= 0x3ff0000000000000) {
        if (u == 0x3ff0000000000000) return left != 0 ? 1.0 : 0.0;
        return (x - x) / (x - x);
    }
    /* Next to 0 the result is 1/2. */
    if (u < 0x3c80000000000000) return 0.5;
    double v = asif_m64_u2d(u);
    asif_m64_dd p = asif_m64_atan_core(asif_m64_atan_leg(v), (asif_m64_dd){v, 0.0}, left);
    asif_m64_guess r = asif_m64_dd_near(asif_m64_atan_half_turns(p), 67);
    if (r.sure != 0) return asif_m64_u2d(r.c);
    uint64_t c = asif_m64_acospi_near(u, left, r.c);
    return asif_m64_u2d(c);
}

#endif
