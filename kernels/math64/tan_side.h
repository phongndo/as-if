/* The side of a midpoint on which a value of tan or tanpi lies, with the limbs of trig_side.h. */
#ifndef ASIF_MATH64_TAN_SIDE_H
#define ASIF_MATH64_TAN_SIDE_H

#include "trig_side.h"

/* 1 if tan(t) > y for y = 2^10 * ym/2^k, 2 if tan(t) < y, and 0 if n limbs do not tell, for an
 * angle t from 0 to pi/2 and ym < 2^54. With `flip` the same for cot(t).
 *
 * The test is sin(t)/2^10 > ym/2^k * cos(t), or this with the two functions exchanged. The factor
 * 2^10 keeps the errors below the margin of asif_m64_order for all y up to 2^64. */
static inline uint32_t asif_m64_ratio_side(uint32_t flip, const uint64_t *t, uint64_t ym,
                                           uint32_t k, asif_m64_size n) {
    uint64_t *a = asif_m64_limbs(n);
    uint64_t *b = asif_m64_limbs(n);
    uint64_t *c = asif_m64_limbs(n);
    uint64_t *d = asif_m64_limbs(n);
    /* a - b over c - d. */
    if (flip != 0) {
        asif_m64_whole(a, 1, n);
        asif_m64_cos_rest(b, t, n);
        asif_m64_copy(c, t, n);
        asif_m64_sin_rest(d, t, n);
    } else {
        asif_m64_copy(a, t, n);
        asif_m64_sin_rest(b, t, n);
        asif_m64_whole(c, 1, n);
        asif_m64_cos_rest(d, t, n);
    }
    asif_m64_shr(a, n, 10);
    asif_m64_shr(b, n, 10);
    asif_m64_mul_limb(c, n, ym);
    asif_m64_shr(c, n, k);
    asif_m64_mul_limb(d, n, ym);
    asif_m64_shr(d, n, k);
    asif_m64_add(a, d, n);
    asif_m64_add(b, c, n);
    uint32_t side = asif_m64_order(a, b, n);
    asif_m64_free(a);
    asif_m64_free(b);
    asif_m64_free(c);
    asif_m64_free(d);
    return side;
}

/* The same for |tan(x)| and x = m * 2^(up - down - 53) with m < 2^53. */
static inline uint32_t asif_m64_tan_side(uint64_t m, uint32_t up, uint32_t down, uint64_t ym,
                                         uint32_t k, asif_m64_size n) {
    uint64_t *t = asif_m64_limbs(n);
    uint32_t q = asif_m64_quarter(t, m, up, down, n);
    uint32_t side = asif_m64_ratio_side(q & 1, t, ym, k, n);
    asif_m64_free(t);
    return side;
}

/* The same for tan(pi * m/2^s) and an angle that is not above pi/2. */
static inline uint32_t asif_m64_tanpi_side(uint64_t m, uint32_t s, uint64_t ym, uint32_t k,
                                           asif_m64_size n) {
    uint64_t *t = asif_m64_limbs(n);
    asif_m64_pi(t, n);
    asif_m64_mul_limb(t, n, m);
    asif_m64_shr(t, n, s);
    uint32_t side = asif_m64_ratio_side(0, t, ym, k, n);
    asif_m64_free(t);
    return side;
}

/* |tan(x)| > 2^10 * ym/2^k, with as many limbs as it takes. */
static inline uint32_t asif_m64_tan_above(uint64_t m, uint32_t up, uint32_t down, uint64_t ym,
                                          uint32_t k) {
    for (asif_m64_size n = (asif_m64_size)(k / 64) + 5;; n = asif_m64_more(n)) {
        uint32_t side = asif_m64_tan_side(m, up, down, ym, k, n);
        if (side != 0) return side & 1;
    }
}

/* tan(pi * m/2^s) > 2^10 * ym/2^k. */
static inline uint32_t asif_m64_tanpi_above(uint64_t m, uint32_t s, uint64_t ym, uint32_t k) {
    for (asif_m64_size n = (asif_m64_size)(k / 64) + 5;; n = asif_m64_more(n)) {
        uint32_t side = asif_m64_tanpi_side(m, s, ym, k, n);
        if (side != 0) return side & 1;
    }
}

#endif
