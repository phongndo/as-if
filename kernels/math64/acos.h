/* acos(x) rounded once to binary64. */
#ifndef ASIF_MATH64_ACOS_H
#define ASIF_MATH64_ACOS_H

#include "atan_core.h"
#include "trig_side.h"

/* The code nearest to acos(x), or to acos(-x) with `left`, which is c or c + 1, for the number x
 * with the code u, from 2^-55 to 1. The midpoint y between them is on the same side of pi/2 as the
 * value. So the value is above y if and only if x < |cos(y)|, or x > |cos(y)| with `left`. Both
 * are never equal. The mask bounds the work: a wrong c, as another rounding mode could give, might
 * ask for 2^32 bits. */
static inline __attribute__((noinline)) uint64_t asif_m64_acos_near(uint64_t u, uint32_t left,
                                                                    uint64_t c) {
    uint64_t m = (u & 0xfffffffffffff) | 0x10000000000000;
    asif_m64_point z = asif_m64_mid(c);
    uint32_t side = asif_m64_trig_above(1, z.m >> 10, 2, (uint32_t)(-61 - z.e) & 2047, m,
                                        1075 - (uint32_t)(u >> 52));
    return c + (side ^ left);
}

static inline double as_if_acos_cr(double x) {
    uint64_t w = asif_m64_d2u(x);
    uint64_t u = w & 0x7fffffffffffffff;
    uint32_t left = (uint32_t)(w >> 63);
    if (u >= 0x3ff0000000000000) {
        if (u == 0x3ff0000000000000) return left != 0 ? 0x1.921fb54442d18p+1 : 0.0;
        return (x - x) / (x - x);
    }
    /* Next to 0 the result is pi/2 rounded, up to 2^-53 above and 2^-55 below. */
    if (u < (left != 0 ? 0x3c80000000000000 : 0x3ca0000000000000)) return 0x1.921fb54442d18p+0;
    double v = asif_m64_u2d(u);
    asif_m64_dd p = asif_m64_atan_core(asif_m64_atan_leg(v), (asif_m64_dd){v, 0.0}, left);
    asif_m64_guess r = asif_m64_dd_near(p, 67);
    if (r.sure != 0) return asif_m64_u2d(r.c);
    uint64_t c = asif_m64_acos_near(u, left, r.c);
    return asif_m64_u2d(c);
}

#endif
