/* The decimal logarithm of a binary64 number, correctly rounded. */
#ifndef ASIF_MATH64_LOG10_H
#define ASIF_MATH64_LOG10_H

#include "log_round.h"

/* 1/ln(10) = HI + LO. */
#define ASIF_M64_INV_LN10_HI 0x1.bcb7b1526e50ep-2
#define ASIF_M64_INV_LN10_LO 0x1.95355baaafad3p-57

static inline double as_if_log10_cr(double x) {
    uint64_t u = asif_m64_d2u(x);
    if (u - 1 >= 0x7fefffffffffffff) return asif_m64_log_special(u);
    if (u == 0x3ff0000000000000) return 0.0;
    asif_m64_scaled n = asif_m64_normalize(u);
    asif_m64_dd y = asif_m64_ln(n);
    asif_m64_dd z = asif_m64_two_prod(y.hi, ASIF_M64_INV_LN10_HI);
    double lo = fma(y.hi, ASIF_M64_INV_LN10_LO, fma(y.lo, ASIF_M64_INV_LN10_HI, z.lo));
    /* The error of z.hi + lo is less than d. If both ends round alike, that is the result. This holds
     * for the powers of 10, whose logarithms are integers. */
    double d = fabs(z.hi) * 0x1p-64;
    if (d > 0x1p-71) d = 0x1p-71;
    double r = z.hi + (lo - d);
    if (r == z.hi + (lo + d)) return r;
    return asif_m64_log_exact(z.hi, lo, n, 0x0280000000000000, 3);
}

#endif
