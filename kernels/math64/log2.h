/* The binary logarithm of a binary64 number, correctly rounded. */
#ifndef ASIF_MATH64_LOG2_H
#define ASIF_MATH64_LOG2_H

#include "log_round.h"

/* 1/ln(2) = HI + LO. */
#define ASIF_M64_INV_LN2_HI 0x1.71547652b82fep+0
#define ASIF_M64_INV_LN2_LO 0x1.777d0ffda0d24p-56

static inline double as_if_log2_cr(double x) {
    uint64_t u = asif_m64_d2u(x);
    if (u - 1 >= 0x7fefffffffffffff) return asif_m64_log_special(u);
    asif_m64_scaled n = asif_m64_normalize(u);
    /* A power of two. */
    if (n.m == 0x0010000000000000) return (double)(int64_t)(n.e - 1074);
    asif_m64_dd y = asif_m64_ln(n);
    asif_m64_dd z = asif_m64_two_prod(y.hi, ASIF_M64_INV_LN2_HI);
    double lo = fma(y.hi, ASIF_M64_INV_LN2_LO, fma(y.lo, ASIF_M64_INV_LN2_HI, z.lo));
    /* The error of z.hi + lo is less than d. If both ends round alike, that is the result. */
    double d = fabs(z.hi) * 0x1p-64;
    if (d > 0x1p-70) d = 0x1p-70;
    double r = z.hi + (lo - d);
    if (r == z.hi + (lo + d)) return r;
    return asif_m64_log_exact(z.hi, lo, n, 0x0200000000000000, 1);
}

#endif
