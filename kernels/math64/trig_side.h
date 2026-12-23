/* The side of a midpoint on which a value of sin, cos, sinpi, cospi or atan2 lies, with limbs of
 * growing precision.
 *
 * An array of n limbs is a number in fixed point here: the last limb is the integer part, and the
 * unit of the first limb is u = 2^(-64(n-1)). The error of every function is a small multiple of u
 * that does not depend on n, because each series is summed from its last term to its first and each
 * step divides the error of the steps before it. asif_m64_order ignores 2^64 u.
 *
 * No difference of two numbers here is negative. For that reason the functions compute 1 - cos(t)
 * and t - sin(t), and the comparisons have positive terms on both sides. */
#ifndef ASIF_MATH64_TRIG_SIDE_H
#define ASIF_MATH64_TRIG_SIDE_H

#include "limbs.h"

/* r = n limbs of a, from limb `low` up. */
static inline void asif_m64_part(uint64_t *r, const uint64_t *a, asif_m64_size low,
                                 asif_m64_size n) {
    for (asif_m64_size i = 0; i < n; i++) r[i] = a[low + i];
}

/* r = c. */
static inline void asif_m64_whole(uint64_t *r, uint64_t c, asif_m64_size n) {
    for (asif_m64_size i = 0; i < n; i++) r[i] = 0;
    r[n - 1] = c;
}

/* r = c / 2^k. */
static inline void asif_m64_dyadic(uint64_t *r, uint64_t c, uint32_t k, asif_m64_size n) {
    asif_m64_whole(r, c, n);
    asif_m64_shr(r, n, k);
}

/* r = a * b, with 2n limbs of space in w. */
static inline void asif_m64_fixed_mul(uint64_t *r, uint64_t *w, const uint64_t *a,
                                      const uint64_t *b, asif_m64_size n) {
    asif_m64_mul(w, a, b, n);
    asif_m64_part(r, w, n - 1, n);
}

/* 1 if a is above b by 2^64 u or more, 2 if b is above a by as much, and else 0. */
static inline uint32_t asif_m64_order(const uint64_t *a, const uint64_t *b, asif_m64_size n) {
    uint64_t *d = asif_m64_limbs(n);
    asif_m64_copy(d, a, n);
    uint64_t less = asif_m64_sub(d, b, n);
    if (less != 0) {
        asif_m64_copy(d, b, n);
        asif_m64_sub(d, a, n);
    }
    uint64_t far = 0;
    for (asif_m64_size i = 1; i < n; i++) far = far | d[i];
    asif_m64_free(d);
    return far == 0 ? 0 : less == 0 ? 1 : 2;
}

/* s = q * atan(1/q) with `terms` terms, for q2 = q*q:
 * s = 1 - (1/3 - (1/5 - ...)/q2)/q2. */
static inline void asif_m64_arctan(uint64_t *s, uint64_t q2, asif_m64_size terms,
                                   asif_m64_size n) {
    uint64_t *t = asif_m64_limbs(n);
    asif_m64_whole(s, 0, n);
    for (asif_m64_size i = 0; i < terms; i++) {
        asif_m64_whole(t, 1, n);
        asif_m64_div_size(t, n, 2 * (terms - 1 - i) + 1);
        asif_m64_div_limb(s, n, q2);
        asif_m64_sub(t, s, n);
        asif_m64_copy(s, t, n);
    }
    asif_m64_free(t);
}

/* p = pi = 16 atan(1/5) - 4 atan(1/239). A limb needs 14 terms of the first series, since
 * 25^14 > 2^64, and 5 of the second. */
static inline void asif_m64_pi(uint64_t *p, asif_m64_size n) {
    uint64_t *s = asif_m64_limbs(n);
    asif_m64_arctan(p, 25, 14 * n, n);
    asif_m64_mul_limb(p, n, 16);
    asif_m64_div_limb(p, n, 5);
    asif_m64_arctan(s, 57121, 5 * n, n);
    asif_m64_mul_limb(s, n, 4);
    asif_m64_div_limb(s, n, 239);
    asif_m64_sub(p, s, n);
    asif_m64_free(s);
}

/* w = 1 - q/((e+1)(e+2)) * (1 - q/((e+3)(e+4)) * (1 - ...)) with 12n products, for q = t*t. */
static inline void asif_m64_tail(uint64_t *w, const uint64_t *q, asif_m64_size e, asif_m64_size n) {
    uint64_t *t = asif_m64_limbs(n);
    uint64_t *v = asif_m64_limbs(2 * n);
    asif_m64_whole(w, 1, n);
    for (asif_m64_size i = 0; i < 12 * n; i++) {
        asif_m64_size j = 2 * (12 * n - 1 - i) + e;
        asif_m64_fixed_mul(t, v, w, q, n);
        asif_m64_div_size(t, n, j + 1);
        asif_m64_div_size(t, n, j + 2);
        asif_m64_whole(w, 1, n);
        asif_m64_sub(w, t, n);
    }
    asif_m64_free(t);
    asif_m64_free(v);
}

/* r = 1 - cos(t) for t from 0 to pi. */
static inline void asif_m64_cos_rest(uint64_t *r, const uint64_t *t, asif_m64_size n) {
    uint64_t *q = asif_m64_limbs(n);
    uint64_t *w = asif_m64_limbs(n);
    uint64_t *v = asif_m64_limbs(2 * n);
    asif_m64_fixed_mul(q, v, t, t, n);
    asif_m64_tail(w, q, 2, n);
    asif_m64_fixed_mul(r, v, q, w, n);
    asif_m64_div_limb(r, n, 2);
    asif_m64_free(q);
    asif_m64_free(w);
    asif_m64_free(v);
}

/* r = t - sin(t) for t from 0 to pi. */
static inline void asif_m64_sin_rest(uint64_t *r, const uint64_t *t, asif_m64_size n) {
    uint64_t *q = asif_m64_limbs(n);
    uint64_t *w = asif_m64_limbs(n);
    uint64_t *c = asif_m64_limbs(n);
    uint64_t *v = asif_m64_limbs(2 * n);
    asif_m64_fixed_mul(q, v, t, t, n);
    asif_m64_tail(w, q, 3, n);
    asif_m64_fixed_mul(c, v, t, q, n);
    asif_m64_div_limb(c, n, 6);
    asif_m64_fixed_mul(r, v, c, w, n);
    asif_m64_free(q);
    asif_m64_free(w);
    asif_m64_free(c);
    asif_m64_free(v);
}

/* 1 if sin(t) > y for y = ym/2^yk, 2 if sin(t) < y, and 0 if n limbs do not tell. With `cosine` the
 * same for cos(t). */
static inline uint32_t asif_m64_angle_side(uint32_t cosine, const uint64_t *t, uint64_t ym,
                                           uint32_t yk, asif_m64_size n) {
    uint64_t *a = asif_m64_limbs(n);
    uint64_t *b = asif_m64_limbs(n);
    uint64_t *y = asif_m64_limbs(n);
    asif_m64_dyadic(y, ym, yk, n);
    if (cosine != 0) {
        asif_m64_whole(a, 1, n);
        asif_m64_cos_rest(b, t, n);
    } else {
        asif_m64_copy(a, t, n);
        asif_m64_sin_rest(b, t, n);
    }
    asif_m64_add(b, y, n);
    uint32_t side = asif_m64_order(a, b, n);
    asif_m64_free(a);
    asif_m64_free(b);
    asif_m64_free(y);
    return side;
}

/* The same for the angle pi * m/2^k, which is not above pi. */
static inline uint32_t asif_m64_sinpi_side(uint32_t cosine, uint64_t m, uint32_t k, uint64_t ym,
                                           uint32_t yk, asif_m64_size n) {
    uint64_t *t = asif_m64_limbs(n);
    asif_m64_pi(t, n);
    asif_m64_mul_limb(t, n, m);
    asif_m64_shr(t, n, k);
    uint32_t side = asif_m64_angle_side(cosine, t, ym, yk, n);
    asif_m64_free(t);
    return side;
}

/* t = x - q pi/2 between 0 and pi/2, for x = m * 2^(up - down - 53) and m < 2^53. Returns q modulo
 * 4. Each of the `up` doublings of the remainder also doubles its error, so pi has `up` more bits
 * here, and the limbs with these bits are cut off at the end. */
static inline uint32_t asif_m64_quarter(uint64_t *t, uint64_t m, uint32_t up, uint32_t down,
                                        asif_m64_size n) {
    asif_m64_size guard = (asif_m64_size)(up / 64) + 1;
    asif_m64_size l = n + guard;
    uint64_t *h = asif_m64_limbs(l);
    uint64_t *r = asif_m64_limbs(l);
    uint64_t *d = asif_m64_limbs(l);
    asif_m64_pi(h, l);
    asif_m64_shr(h, l, 1);
    asif_m64_dyadic(r, m, down + 53, l);
    uint32_t q = 0;
    for (asif_m64_size i = 0; i < (asif_m64_size)up; i++) {
        asif_m64_copy(d, r, l);
        asif_m64_add(r, d, l);
        asif_m64_copy(d, r, l);
        uint64_t less = asif_m64_sub(d, h, l);
        q = 2 * q;
        if (less == 0) {
            asif_m64_copy(r, d, l);
            q = q + 1;
        }
    }
    asif_m64_part(t, r, guard, n);
    asif_m64_free(h);
    asif_m64_free(r);
    asif_m64_free(d);
    return q & 3;
}

/* 1 if |sin(x)| > y, 2 if |sin(x)| < y, and 0 if n limbs do not tell, for x and y as above. With
 * `cosine` the same for |cos(x)|. */
static inline uint32_t asif_m64_trig_side(uint32_t cosine, uint64_t m, uint32_t up, uint32_t down,
                                          uint64_t ym, uint32_t yk, asif_m64_size n) {
    uint64_t *t = asif_m64_limbs(n);
    uint32_t q = asif_m64_quarter(t, m, up, down, n);
    /* An odd number of quarter turns exchanges the two functions. */
    uint32_t other = (q & 1) ^ (uint32_t)(cosine != 0);
    uint32_t side = asif_m64_angle_side(other, t, ym, yk, n);
    asif_m64_free(t);
    return side;
}

/* 1 if atan2(b/2^kb, a/2^ka) > y for y = ym/2^yk between 0 and pi, 2 if it is less, and 0 if n
 * limbs do not tell. With `left` the same for -a/2^ka. For b > 0 the angle is above y if and only
 * if b cos(y) > a sin(y). */
static inline uint32_t asif_m64_atan2_side(uint64_t b, uint32_t kb, uint64_t a, uint32_t ka,
                                           uint32_t left, uint64_t ym, uint32_t yk,
                                           asif_m64_size n) {
    uint64_t *t = asif_m64_limbs(n);
    uint64_t *s = asif_m64_limbs(n);
    uint64_t *c = asif_m64_limbs(n);
    uint64_t *o = asif_m64_limbs(n);
    asif_m64_dyadic(t, ym, yk, n);
    asif_m64_sin_rest(s, t, n);
    asif_m64_cos_rest(c, t, n);
    asif_m64_dyadic(o, b, kb, n);
    asif_m64_mul_limb(c, n, b);
    asif_m64_shr(c, n, kb);
    asif_m64_mul_limb(t, n, a);
    asif_m64_shr(t, n, ka);
    asif_m64_mul_limb(s, n, a);
    asif_m64_shr(s, n, ka);
    /* b + a (y - sin y) against b (1 - cos y) + a y, with a on the other side for `left`. */
    if (left != 0) {
        asif_m64_add(o, t, n);
        asif_m64_add(c, s, n);
    } else {
        asif_m64_add(o, s, n);
        asif_m64_add(c, t, n);
    }
    uint32_t side = asif_m64_order(o, c, n);
    asif_m64_free(t);
    asif_m64_free(s);
    asif_m64_free(c);
    asif_m64_free(o);
    return side;
}

/* The functions below double the number of limbs until it tells, and return 1 for "above" and 0 for
 * "below". At first there are 192 bits or more behind the last bit of y, and 64 of them are the
 * margin of asif_m64_order. */

/* sin(pi m/2^k) > ym/2^yk, or cos(pi m/2^k) > ym/2^yk. */
static inline uint32_t asif_m64_sinpi_above(uint32_t cosine, uint64_t m, uint32_t k, uint64_t ym,
                                            uint32_t yk) {
    for (asif_m64_size n = (asif_m64_size)(yk / 64) + 5;; n = asif_m64_more(n)) {
        uint32_t side = asif_m64_sinpi_side(cosine, m, k, ym, yk, n);
        if (side != 0) return side & 1;
    }
}

/* |sin(x)| > ym/2^yk, or |cos(x)| > ym/2^yk, for x = m * 2^(up - down - 53) and m < 2^53. */
static inline uint32_t asif_m64_trig_above(uint32_t cosine, uint64_t m, uint32_t up, uint32_t down,
                                           uint64_t ym, uint32_t yk) {
    for (asif_m64_size n = (asif_m64_size)(yk / 64) + 5;; n = asif_m64_more(n)) {
        uint32_t side = asif_m64_trig_side(cosine, m, up, down, ym, yk, n);
        if (side != 0) return side & 1;
    }
}

/* atan2(b/2^kb, a/2^ka) > ym/2^yk, or atan2(b/2^kb, -a/2^ka) > ym/2^yk. */
static inline uint32_t asif_m64_atan2_above(uint64_t b, uint32_t kb, uint64_t a, uint32_t ka,
                                            uint32_t left, uint64_t ym, uint32_t yk) {
    for (asif_m64_size n = (asif_m64_size)(yk / 64) + 5;; n = asif_m64_more(n)) {
        uint32_t side = asif_m64_atan2_side(b, kb, a, ka, left, ym, yk, n);
        if (side != 0) return side & 1;
    }
}

#endif
