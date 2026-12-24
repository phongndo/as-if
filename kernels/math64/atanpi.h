/* atan(x)/pi rounded once to binary64. */
#ifndef ASIF_MATH64_ATANPI_H
#define ASIF_MATH64_ATANPI_H

#include "atan_core.h"
#include "atan_side.h"

/* The code nearest to atan(x)/pi, which is c or c + 1, for the number x with the code u, below
 * 2^56. The value is never the midpoint between them. The mask bounds the work: a wrong c, as
 * another rounding mode could give, might ask for 2^32 bits. */
static inline __attribute__((noinline)) uint64_t asif_m64_atanpi_near(uint64_t u, uint64_t c) {
    uint32_t e = (uint32_t)(u >> 52);
    uint64_t f = u & 0xfffffffffffff;
    uint64_t m = e == 0 ? f : f | 0x10000000000000;
    uint32_t k = e == 0 ? 1 : e;
    asif_m64_point z = asif_m64_mid(c);
    uint32_t side = asif_m64_atanpi_above(m, k < 1075 ? 1075 - k : 0, 1, k < 1075 ? 0 : k - 1075,
                                          z.m >> 10, (uint32_t)(-10 - z.e) & 2047);
    return c + side;
}

static inline double as_if_atanpi_cr(double x) {
    uint64_t w = asif_m64_d2u(x);
    uint64_t u = w & 0x7fffffffffffffff;
    uint64_t sign = w & 0x8000000000000000;
    if (u >= 0x4370000000000000) {
        if (u > 0x7ff0000000000000) return x + x;
        /* From 2^56 on, 1/x is too small for another result than that for infinity. */
        return asif_m64_u2d(sign | 0x3fe0000000000000);
    }
    /* The only results without rounding. */
    if (u == 0) return x;
    if (u == 0x3ff0000000000000) return asif_m64_u2d(sign | 0x3fd0000000000000);
    asif_m64_guess r =
        u < 0x3db0000000000000
            ? asif_m64_atanpi_tiny(u)
            : asif_m64_dd_near(asif_m64_atan_half_turns(asif_m64_atan_word(asif_m64_u2d(u))), 67);
    if (r.sure != 0) return asif_m64_u2d(sign | r.c);
    uint64_t c = asif_m64_atanpi_near(u, r.c);
    return asif_m64_u2d(sign | c);
}

#endif
