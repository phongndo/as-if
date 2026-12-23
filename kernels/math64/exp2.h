/* 2^x rounded once to binary64. */
#ifndef ASIF_MATH64_EXP2_H
#define ASIF_MATH64_EXP2_H

#include "exp_core.h"
#include "power_round.h"

static inline double as_if_exp2_cr(double x) {
    /* 2^-1075 is the midpoint between 0 and the least number, and goes to 0. */
    if (!(x > -1075.0 && x < 1024.0)) {
        if (x > 0.0) return asif_m64_u2d(0x7ff0000000000000);
        if (x < 0.0) return 0.0;
        return x + x;
    }
    /* x = k/128 + r without error, and r * ln(2) = rh + rl. */
    double k = rint(x * 128.0);
    int n = (int)k;
    double r = x - k * 0x1p-7;
    double rh = r * 0x1.62e42fefa39efp-1;
    double rl = fma(r, 0x1.62e42fefa39efp-1, -rh) + r * 0x1.abc9e3b39803fp-56;
    asif_m64_dd p = asif_m64_exp_core(rh, rl, (uint32_t)n & 127);
    return asif_m64_power_round(p, n >> 7, x, 0x200000000000000, 1);
}

#endif
