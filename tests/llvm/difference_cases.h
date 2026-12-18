#ifndef AS_IF_DIFFERENCE_CASES_H
#define AS_IF_DIFFERENCE_CASES_H

#include "subtract.h"

static inline void difference_pair(struct format f, uint64_t *seed, unsigned j,
                                   uint64_t *x, uint64_t *y) {
    uint64_t mask = 2*f.sign - 1, n = UINT64_C(1) << f.frac;
    uint64_t u = draw(seed) & mask, v = draw(seed) & mask;
    if (j < 1024) {
        u = edge(f, j >> 5);
        v = edge(f, j);
    } else if ((j & 7) < 6) {
        /* Both sides of the sign change, 2x and 3x. Include exact
         * cancellation, subnormal differences and overflowing products. */
        uint64_t m = (f.bias + 1) * n + ((j & 4) ? n/2 : 0);
        if (j & 8) u &= f.sign | (4*n-1);
        uint64_t centre = (j & 6) == 0 ? u : product(f, u, m);
        v = (centre + v%5 - 2) & mask;
    }
    *x = u;
    *y = v;
}

#endif
