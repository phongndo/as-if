/* The last step of expm1, sinh, cosh and tanh. */
#ifndef ASIF_MATH64_HYPER_NEAR_H
#define ASIF_MATH64_HYPER_NEAR_H

#include "dd_round.h"
#include "expm1_core.h"
#include "hyper_side.h"

/* The code nearest to F(t), which is c or c + 1. F is the function `kind` of hyper_side.h, and
 * t >= 2^-1022 the number with the code u. F(t) is never the midpoint between them. */
static inline __attribute__((noinline)) uint64_t asif_m64_hyper_near(uint32_t kind, uint64_t u,
                                                                     uint64_t c) {
    asif_m64_point z = asif_m64_mid(c);
    uint32_t side = asif_m64_hyper_above(kind, (u & 0xfffffffffffff) | 0x10000000000000,
                                         (uint32_t)(1075 - (int)(u >> 52)), z.m, z.e);
    return c + side;
}

/* The code nearest to a number that differs from e^x / 2^d by less than 2^-76 of it, or a neighbor,
 * for 40 <= x <= 711 and a result below 2^1024. */
static inline asif_m64_guess asif_m64_exp_far(double x, int d) {
    asif_m64_scaled_dd y = asif_m64_exp_parts(x);
    int k = y.k - d;
    double u = y.p.hi + (y.p.lo + 0x1.5p-69);
    double v = y.p.hi + (y.p.lo - 0x1.5p-69);
    if (u == v && k <= 1022)
        return (asif_m64_guess){asif_m64_d2u(u) + ((uint64_t)(int64_t)k << 52), 1};
    return asif_m64_dd_code(y.p, k, 69);
}

#endif
