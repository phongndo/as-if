/* atan(x) rounded once to binary64. */
#ifndef ASIF_MATH64_ATAN_H
#define ASIF_MATH64_ATAN_H

#include "atan_core.h"
#include "atan_near.h"

static inline double as_if_atan_cr(double x) {
    uint64_t w = asif_m64_d2u(x);
    uint64_t u = w & 0x7fffffffffffffff;
    uint64_t sign = w & 0x8000000000000000;
    if (u >= 0x4370000000000000) {
        if (u > 0x7ff0000000000000) return x + x;
        /* From 2^56 on, 1/x is too small for another result than that for infinity. */
        return asif_m64_u2d(sign | 0x3ff921fb54442d18);
    }
    /* Below 2^-27 the cubic term is less than a quarter of a unit in the last place. */
    if (u < 0x3e40000000000000) return x;
    asif_m64_guess r = asif_m64_dd_near(asif_m64_atan_word(asif_m64_u2d(u)), 67);
    if (r.sure != 0) return asif_m64_u2d(sign | r.c);
    uint64_t c = asif_m64_atan2_near((u & 0xfffffffffffff) | 0x10000000000000, 0x10000000000000,
                                     (int)(u >> 52) - 1023, 0, r.c);
    return asif_m64_u2d(sign | c);
}

#endif
