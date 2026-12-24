/* 10^x rounded once to binary64. */
#ifndef ASIF_MATH64_EXP10_H
#define ASIF_MATH64_EXP10_H

#include "exp_core.h"
#include "power_round.h"

static inline double as_if_exp10_cr(double x) {
    /* The first bound is 1024*log10(2), rounded down. 10^-324 is less than half of the least number. */
    if (!(x <= 0x1.34413509f79fep+8 && x > -324.0)) {
        if (x > 0.0) return asif_m64_u2d(0x7ff0000000000000);
        if (x < 0.0) return 0.0;
        return x + x;
    }
    /* 10^23 is a midpoint, and goes to the even number below it. */
    if (x == 23.0) return 0x1.52d02c7e14af6p+76;
    /* x = k*log10(2)/128 + d, up to the part of the constant after its first 31 bits. The product and
     * the difference are exact. Then r = x*ln(10) - k*ln(2)/128 has that part in its second word. */
    double k = rint(x * 0x1.a934f0979a371p+8);
    int n = (int)k;
    double d = x - k * 0x1.3441350ap-9;
    asif_m64_dd a = asif_m64_two_prod(d, 0x1.26bb1bbb55516p+1);
    double low = fma(k, 0x1.348e4c44056f6p-45, fma(d, -0x1.f48ad494ea3e9p-53, a.lo));
    asif_m64_dd r = asif_m64_fast_two_sum(a.hi, low);
    asif_m64_dd p = asif_m64_exp_core(r.hi, r.lo, (uint32_t)n & 127);
    return asif_m64_power_round(p, n >> 7, x, 0x280000000000000, 3);
}

#endif
