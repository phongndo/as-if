/* sqrt(x*x + y*y) rounded once to binary32.
 *
 * Both squares are exact in binary64. Their sum and the root are not, but they keep the order of
 * their arguments and are exact at every midpoint of binary32. So the root in binary64 is on the
 * correct side of each midpoint, or it is that midpoint. A midpoint has 28 zero bits at its end,
 * and only then the exact x*x + y*y is compared with the square of the root. */
#ifndef ASIF_MATH64_HYPOTF_H
#define ASIF_MATH64_HYPOTF_H

#include "base.h"

static inline float as_if_hypotf_cr(float x, float y) {
    double a = (double)x * (double)x;
    double b = (double)y * (double)y;
    double r = sqrt(a + b);
    uint64_t u = asif_m64_d2u(r);
    if (u >= 0x7ff0000000000000) {
        /* An infinity counts, even if the other argument is a NaN. */
        if ((asif_m64_f2u(x) & 0x7fffffff) == 0x7f800000) return asif_m64_u2f(0x7f800000);
        if ((asif_m64_f2u(y) & 0x7fffffff) == 0x7f800000) return asif_m64_u2f(0x7f800000);
        return x + y;
    }
    if ((u & 0xfffffff) == 0) {
        double high = a < b ? b : a;
        double low = a < b ? a : b;
        /* If r is a midpoint, then r*r is exact, and d compares with `low` as r*r - high does. */
        double d = r * r - high;
        if (d < low) u = u + 1;
        else if (d > low) u = u - 1;
    }
    return (float)asif_m64_u2d(u);
}

#endif
