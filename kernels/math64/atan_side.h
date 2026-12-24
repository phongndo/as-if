/* The side of a midpoint on which atan(x)/pi lies, with limbs of growing precision as in
 * trig_side.h. */
#ifndef ASIF_MATH64_ATAN_SIDE_H
#define ASIF_MATH64_ATAN_SIDE_H

#include "trig_side.h"

/* 1 if atan2(b/2^kb, a/2^ka) > pi y for y = ym/2^yk between 0 and 1/2, 2 if it is less, and 0 if n
 * limbs do not tell. This is asif_m64_atan2_side for the angle pi y. */
static inline uint32_t asif_m64_atanpi_side(uint64_t b, uint32_t kb, uint64_t a, uint32_t ka,
                                            uint64_t ym, uint32_t yk, asif_m64_size n) {
    uint64_t *t = asif_m64_limbs(n);
    uint64_t *s = asif_m64_limbs(n);
    uint64_t *c = asif_m64_limbs(n);
    uint64_t *o = asif_m64_limbs(n);
    asif_m64_pi(t, n);
    asif_m64_mul_limb(t, n, ym);
    asif_m64_shr(t, n, yk);
    asif_m64_sin_rest(s, t, n);
    asif_m64_cos_rest(c, t, n);
    asif_m64_dyadic(o, b, kb, n);
    asif_m64_mul_limb(c, n, b);
    asif_m64_shr(c, n, kb);
    asif_m64_mul_limb(t, n, a);
    asif_m64_shr(t, n, ka);
    asif_m64_mul_limb(s, n, a);
    asif_m64_shr(s, n, ka);
    /* With t = pi y, b + a (t - sin t) against b (1 - cos t) + a t. */
    asif_m64_add(o, s, n);
    asif_m64_add(c, t, n);
    uint32_t side = asif_m64_order(o, c, n);
    asif_m64_free(t);
    asif_m64_free(s);
    asif_m64_free(c);
    asif_m64_free(o);
    return side;
}

/* atan2(b/2^kb, a/2^ka) > pi ym/2^yk: 1 or 0. */
static inline uint32_t asif_m64_atanpi_above(uint64_t b, uint32_t kb, uint64_t a, uint32_t ka,
                                             uint64_t ym, uint32_t yk) {
    for (asif_m64_size n = (asif_m64_size)(yk / 64) + 5;; n = asif_m64_more(n)) {
        uint32_t side = asif_m64_atanpi_side(b, kb, a, ka, ym, yk, n);
        if (side != 0) return side & 1;
    }
}

#endif
