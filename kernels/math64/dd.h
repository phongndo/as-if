/* Sums, products, quotients and roots of double-doubles x = x.hi + x.lo with |x.lo| <= 2^-50 |x.hi|,
 * while nothing overflows and no product comes close to the smallest numbers.
 *
 * The high word of each result is the rounded result for the high words. Only the low word has an
 * error. asif_m64_dd_norm makes the low word small again. */
#ifndef ASIF_MATH64_DD_H
#define ASIF_MATH64_DD_H

#include "base.h"

/* The same number, with |lo| <= 2^-53 |hi|. */
static inline asif_m64_dd asif_m64_dd_norm(asif_m64_dd x) {
    return asif_m64_fast_two_sum(x.hi, x.lo);
}

/* x + y. The error is small against |x| + |y|, and not against a sum that cancels. */
static inline asif_m64_dd asif_m64_dd_add(asif_m64_dd x, asif_m64_dd y) {
    asif_m64_dd s = asif_m64_two_sum(x.hi, y.hi);
    return (asif_m64_dd){s.hi, s.lo + (x.lo + y.lo)};
}

/* x * a */
static inline asif_m64_dd asif_m64_dd_mul_d(asif_m64_dd x, double a) {
    asif_m64_dd p = asif_m64_two_prod(x.hi, a);
    return (asif_m64_dd){p.hi, fma(x.lo, a, p.lo)};
}

/* x * y */
static inline asif_m64_dd asif_m64_dd_mul(asif_m64_dd x, asif_m64_dd y) {
    asif_m64_dd p = asif_m64_two_prod(x.hi, y.hi);
    return (asif_m64_dd){p.hi, fma(x.hi, y.lo, fma(x.lo, y.hi, p.lo))};
}

/* x / y. The remainder of the first quotient is exact. */
static inline asif_m64_dd asif_m64_dd_div(asif_m64_dd x, asif_m64_dd y) {
    double q = x.hi / y.hi;
    double r = fma(-q, y.hi, x.hi);
    return (asif_m64_dd){q, fma(-q, y.lo, r + x.lo) / y.hi};
}

/* sqrt(x) for x > 0. The remainder of the first root is exact. */
static inline asif_m64_dd asif_m64_dd_sqrt(asif_m64_dd x) {
    double r = sqrt(x.hi);
    double e = fma(-r, r, x.hi);
    return (asif_m64_dd){r, (e + x.lo) * 0.5 / r};
}

#endif
