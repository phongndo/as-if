/* e^x rounded once to binary64. */
#ifndef ASIF_MATH64_EXP_H
#define ASIF_MATH64_EXP_H

#include "exp_core.h"
#include "power_round.h"

static inline double as_if_exp_cr(double x) {
    if (!(x > -746.0 && x <= 0x1.62e42fefa39efp+9)) {
        if (x > 0.0) return asif_m64_u2d(0x7ff0000000000000);
        if (x < 0.0) return 0.0;
        return x + x;
    }
    /* x = k*ln(2)/128 + r. The product with the first part of ln(2)/128, which has 36 bits, and the
     * difference are exact. If that difference is the smaller term of the sum, the sum has an error
     * below 2^-81. */
    double k = rint(x * 0x1.71547652b82fep+7);
    int n = (int)k;
    asif_m64_dd r = asif_m64_fast_two_sum(x - k * 0x1.62e42fefap-8, k * -0x1.cf79abc9e3b3ap-47);
    asif_m64_dd p = asif_m64_exp_core(r.hi, r.lo, (uint32_t)n & 127);
    return asif_m64_power_round(p, n >> 7, x, 0, 0);
}

#endif
