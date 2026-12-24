/* The side of a number on which e^t - 1, 1 - e^-t, sinh(t), cosh(t) or tanh(t) lies for t > 0, with
 * limbs of growing precision. It is the slow path of expm1, sinh, cosh and tanh. Each function
 * grows, so log1p(x) > y if and only if x > e^y - 1, and asinh, acosh and atanh work the same way.
 *
 * t = k ln(2) + r with r from 0 to 1. So e^t = 2^k e^r and e^-t = 2^-k e^-r, and after a division
 * by 2^k no number here is large. The comparisons have positive terms on both sides:
 *
 *   e^t - 1 > z       e^r > 2^-k z + 2^-k
 *   1 - e^-t > z      1 > z + d                      d = e^-t = 2^-k e^-r
 *   sinh(t) > z       e^r/2 > 2^-k z + 2^-2k e^-r/2
 *   cosh(t) > z       e^r/2 + 2^-2k e^-r/2 > 2^-k z
 *   tanh(t) > z       1 > z + d + z d                d = e^-2t
 *
 * The numbers are in fixed point as in trig_side.h, and the errors do not depend on n either. */
#ifndef ASIF_MATH64_HYPER_SIDE_H
#define ASIF_MATH64_HYPER_SIDE_H

#include "trig_side.h"

/* The functions. */
#define ASIF_M64_EXPM1 0 /* e^t - 1 */
#define ASIF_M64_REST 1  /* 1 - e^-t */
#define ASIF_M64_SINH 2
#define ASIF_M64_COSH 3
#define ASIF_M64_TANH 4

/* floor(2^448 * ln(2)), and a limb for the integer part. */
static const uint64_t ASIF_M64_LN2[8] = {
    0xed2eae35c1382144, 0x559552fb4afa1b10, 0xe7b876206debac98, 0x8a0d175b8baafa2b,
    0x40f343267298b62d, 0xc9e3b39803f2f6af, 0xb17217f7d1cf79ab, 0x0000000000000000,
};

/* p = ln(2) = 2/3 * (1 + (1/3 + (1/5 + ...)/9)/9). A limb needs 21 terms, since 9^21 > 2^64. */
static inline void asif_m64_ln_two_sum(uint64_t *p, asif_m64_size n) {
    uint64_t *t = asif_m64_limbs(n);
    asif_m64_whole(p, 0, n);
    for (asif_m64_size i = 0; i < 21 * n; i++) {
        asif_m64_whole(t, 1, n);
        asif_m64_div_size(t, n, 2 * (21 * n - 1 - i) + 1);
        asif_m64_div_limb(p, n, 9);
        asif_m64_add(p, t, n);
    }
    asif_m64_mul_limb(p, n, 2);
    asif_m64_div_limb(p, n, 3);
    asif_m64_free(t);
}

/* p = ln(2), from the table if it has enough limbs. */
static inline void asif_m64_ln_two(uint64_t *p, asif_m64_size n) {
    if (n <= 8) asif_m64_part(p, ASIF_M64_LN2, 8 - n, n);
    else asif_m64_ln_two_sum(p, n);
}

/* r = r - k ln(2) for r from 0 to 2048. Returns the k that leaves r between 0 and 1. 5909/4096 is
 * just below 1/ln(2), so k < 2956. For other arguments k is wrong, but still below 4096. */
static inline uint32_t asif_m64_ln_split(uint64_t *r, asif_m64_size n) {
    uint64_t *w = asif_m64_limbs(n);
    asif_m64_copy(w, r, n);
    asif_m64_mul_limb(w, n, 5909);
    uint64_t q = w[n - 1] >> 12 & 4095;
    asif_m64_ln_two(w, n);
    asif_m64_mul_limb(w, n, q);
    asif_m64_sub(r, w, n);
    asif_m64_free(w);
    return (uint32_t)q;
}

/* w = e^r, or e^-r with `minus`, for r from 0 to 1. The series 1 + x (1 + x/2 (1 + x/3 (...))) for
 * x = r/256 with 6n products, and then 8 squares. */
static inline void asif_m64_exp_limbs(uint64_t *w, const uint64_t *r, uint32_t minus,
                                      asif_m64_size n) {
    uint64_t *x = asif_m64_limbs(n);
    uint64_t *t = asif_m64_limbs(n);
    uint64_t *v = asif_m64_limbs(2 * n);
    asif_m64_copy(x, r, n);
    asif_m64_shr(x, n, 8);
    asif_m64_whole(w, 1, n);
    for (asif_m64_size i = 0; i < 6 * n; i++) {
        asif_m64_fixed_mul(t, v, w, x, n);
        asif_m64_div_size(t, n, 6 * n - i);
        asif_m64_whole(w, 1, n);
        if (minus != 0) asif_m64_sub(w, t, n);
        else asif_m64_add(w, t, n);
    }
    for (asif_m64_size i = 0; i < 8; i++) {
        asif_m64_copy(t, w, n);
        asif_m64_fixed_mul(w, v, t, t, n);
    }
    asif_m64_free(x);
    asif_m64_free(t);
    asif_m64_free(v);
}

/* z = 2^-k * zm * 2^ze for zm >= 2^63, or a number from 2^61 up if that is 2^62 or more. */
static inline void asif_m64_hyper_level(uint64_t *z, uint64_t zm, int ze, uint32_t k,
                                        asif_m64_size n) {
    asif_m64_dyadic(z, zm, ze > (int)k - 2 ? 2 : k - (uint32_t)ze, n);
}

/* 1 if the function `kind` of t = m/2^s is above z = zm * 2^ze, 2 if it is below, and 0 if n limbs
 * do not tell. */
static inline uint32_t asif_m64_hyper_side(uint32_t kind, uint64_t m, uint32_t s, uint64_t zm,
                                           int ze, asif_m64_size n) {
    uint64_t *r = asif_m64_limbs(n);
    uint64_t *x = asif_m64_limbs(n);
    uint64_t *y = asif_m64_limbs(n);
    uint64_t *z = asif_m64_limbs(n);
    uint64_t *p = asif_m64_limbs(n);
    uint64_t *v = asif_m64_limbs(2 * n);
    asif_m64_dyadic(r, m, s, n);
    if (kind > ASIF_M64_COSH) asif_m64_mul_limb(r, n, 2);
    uint32_t k = asif_m64_ln_split(r, n);
    if (kind == ASIF_M64_EXPM1) {
        asif_m64_exp_limbs(x, r, 0, n);
        asif_m64_dyadic(y, 1, k, n);
        asif_m64_hyper_level(z, zm, ze, k, n);
    } else if (kind == ASIF_M64_SINH || kind == ASIF_M64_COSH) {
        asif_m64_exp_limbs(x, r, 0, n);
        asif_m64_shr(x, n, 1);
        asif_m64_exp_limbs(y, r, 1, n);
        asif_m64_shr(y, n, 2 * k + 1);
        asif_m64_hyper_level(z, zm, ze, k, n);
    } else {
        asif_m64_whole(x, 1, n);
        asif_m64_exp_limbs(y, r, 1, n);
        asif_m64_shr(y, n, k);
        asif_m64_hyper_level(z, zm, ze, 0, n);
    }
    if (kind > ASIF_M64_COSH) asif_m64_fixed_mul(p, v, z, y, n);
    if (kind == ASIF_M64_COSH) asif_m64_add(x, y, n);
    else asif_m64_add(z, y, n);
    asif_m64_add(z, p, n);
    uint32_t side = asif_m64_order(x, z, n);
    asif_m64_free(r);
    asif_m64_free(x);
    asif_m64_free(y);
    asif_m64_free(z);
    asif_m64_free(p);
    asif_m64_free(v);
    return side;
}

/* 1 if F(t) > z and 0 if F(t) < z, for t = m/2^s with 0 < t < 1024 and z = zm * 2^ze with
 * zm >= 2^63. F is e^t - 1, 1 - e^-t, sinh, cosh or tanh for the `kind` 0, 1, 2, 3 or 4. No other
 * condition: z may be far away, and m may have trailing zeros. F(t) = z does not occur.
 *
 * At first there are 129 bits or more behind the last bits of m/2^s and z, and 64 of them are the
 * margin of asif_m64_order. That decides from a distance of 2^-128 z. */
static inline uint32_t asif_m64_hyper_above(uint32_t kind, uint64_t m, uint32_t s, uint64_t zm,
                                            int ze) {
    uint32_t low = ze < 0 ? 0 - (uint32_t)ze : 0;
    if (low < s) low = s;
    for (asif_m64_size n = (asif_m64_size)(low / 64) + 4;; n = asif_m64_more(n)) {
        uint32_t side = asif_m64_hyper_side(kind, m, s, zm, ze, n);
        if (side != 0) return side & 1;
    }
}

#endif
