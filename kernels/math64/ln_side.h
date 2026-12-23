/* On which side of a number is a power? The exact slow path of exp, exp2, log, log2 and pow.
 *
 * When a fast path cannot decide a rounding, one question is left: is b^y above or below z, for a
 * midpoint z or y? The answer is the sign of y*ln(b) - ln(z). Here y is a dyadic number, z = m*2^k
 * is a positive one, and b is the number e or another positive dyadic number:
 *
 *   exp(x) against z       b = e, y = x
 *   exp2(x) against z      b = 2, y = x
 *   log(x) against y       b = e, z = x, and the answer turned around
 *   log2(x) against y      b = 2, z = x, and the answer turned around
 *   pow(x, y) against z    b = x
 *
 * A mantissa m is a multiple of 2^-57 in [1, 2) and its argument is M = m*2^57.
 *
 * Everything is in fixed point with n limbs, of which the lowest n - 2 are the fraction. If the
 * two sides are closer than the lowest n/3 limbs can tell, the program starts again with twice as
 * many. */
#ifndef ASIF_MATH64_LN_SIDE_H
#define ASIF_MATH64_LN_SIDE_H

#include "limbs.h"

/* The first number of limbs. It gives 320 bits of fraction, and decides from a distance of
 * 2^-191. */
#define ASIF_M64_LN_START 7

/* floor(2^320 * ln(c/32)) for c = 32, ..., 64. */
static const uint64_t ASIF_M64_LN[33][5] = {
    {0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
     0x0000000000000000, 0x0000000000000000},
    {0x8a38a3ffec979e9d, 0xdf6c758fe3673dcd, 0xaefae14cddf35ad1,
     0x3e3f04f1ef229fae, 0x07e0a6c39e0cc013},
    {0x6172da6bde861006, 0x71851f0a96f69849, 0xd3474d3375b52596,
     0xbe64b8b775997898, 0x0f85186008b15330},
    {0x284ac3feba4a6521, 0x812f38a034b59afd, 0x50c1ef65087fdf23,
     0xe499b9ed19b640ce, 0x16f0d28ae56b4b9b},
    {0x9e05a342cfca2ad7, 0xdd0897c1ff917c95, 0xb94ebc4017f6f957,
     0xea87ffe1fe9e155d, 0x1e27076e2af2e5e9},
    {0xbdef2e4cc81786ff, 0x3603f226de50d341, 0xfbc9070f7e29fbad,
     0x0bb8e203edf4d109, 0x252aa5f03fea4698},
    {0xedbafdfd023311f9, 0xc0acfed6d928291d, 0xd55c7355fdf3e631,
     0xe7c4140e424775fc, 0x2bfe60e14f27a790},
    {0x9ba61844978b7d19, 0x13daa19ed7f0a39d, 0xa0bed3cf71766947,
     0x8260ea71712cec4c, 0x32a4b539e8ad68ec},
    {0xa192a8fd7cdd3baa, 0x70f133f564bfc746, 0xc765ea7411adc1b1,
     0x4bb03de5ff734495, 0x391fef8f35344358},
    {0xe9c83e0f6589e221, 0x165f74d56916ddaa, 0x40584455b22c817b,
     0xaa8cd86f29a59412, 0x3f7230dabc7c551a},
    {0x499727b2dc48152f, 0xc3c8dc3995940f17, 0x067d04a43c19f534,
     0x731f55c41b8b823f, 0x459d72aeae98380e},
    {0xf5fc616e20cd5936, 0x4cf267553164478e, 0x77ad6fb226f15213,
     0xb3246a14206cf37b, 0x4ba38aeb8474c270},
    {0xaf120d6ebba85f7d, 0xb5eeb55ca973fc98, 0x72cd24c00b44393c,
     0x2decdeccf1cd1057, 0x51862f08717b09f4},
    {0x3f984c404ca76681, 0x4df9cbb7645143dc, 0x80b4a6b429a4bb09,
     0x36383dc7fe1159f3, 0x5746f6fd60272942},
    {0x505d2dc14ac65d2a, 0xbc92784d23446f02, 0xdde10dcea59757bb,
     0x89314feb4fbde5aa, 0x5ce75fdaef401a73},
    {0x2fbbd96820267cbf, 0x501f739cc6f53831, 0xc63281b40515a31f,
     0x9c620440f055b3ff, 0x6268ce1b05096ad6},
    {0xc2df0cb19edaebb7, 0xb38ad78ec59e3b60, 0x7d20ffb34547d7c2,
     0xda35d9bd01488606, 0x67cc8fb2fe612fca},
    {0xf528ac22e8c5ff87, 0xaa8920b12b96a198, 0x53ab4d08603cf111,
     0xfbb6aba63878ef20, 0x6d13ddef323d8a32},
    {0x432551faf9ba7754, 0xe1e267eac97f8e8d, 0x8ecbd4e8235b8362,
     0x97607bcbfee6892b, 0x723fdf1e6a6886b0},
    {0x2451e71d7d60fbbe, 0x250ff6995c94d3aa, 0x50684ce6bafcfd59,
     0x989a927476e1fe9f, 0x7751a813071282fb},
    {0xc07f81b3669c3df9, 0xea5ce16b9dfd6268, 0x649117429ec747b1,
     0x720ec44c73d75cf5, 0x7c4a3d7ebc1bb2cd},
    {0x0ba664483605037f, 0xa25591cfd7258b51, 0x4b8b8c4c34ebb89e,
     0xe34aebf73ffe346e, 0x812a952d2e87f634},
    {0x60e4aff46ea5168f, 0x90936f50c52fb7f6, 0x366fbbf35d3ed11a,
     0xc4bdd99effe69b64, 0x85f39721295415b4},
    {0x50a4b66c38859b27, 0x26dfe9520e33c3df, 0x3a330f341cf1faee,
     0x799d1cb2f14054ed, 0x8aa61e97a6af4d4c},
    {0x6e709121ab58d60f, 0x9a4b1c065ba0cde2, 0xca4f4817696ad39f,
     0x62cd2f9f1e35f2e7, 0x8f42faf3820681ef},
    {0xb09a0aaea10dfdb1, 0x7437d6659ec6647e, 0x527d7309433bbdf4,
     0xc1f9edcb438ffc03, 0x93caf0944d88d75b},
    {0xd3bc93b7e748ff9a, 0x4042089c636df445, 0x0b7013338119ba91,
     0xac850fab36cdee18, 0x983eb99a7885f0fd},
    {0xbc176f0ab57fe9db, 0x41e7a8452170e2c2, 0x1717c9e700413260,
     0x221301b6f8c38f62, 0x9c9f069ab150cd4e},
    {0x6471b5af1bb82762, 0x247c0b842a5e02a7, 0x4486ea2756f59974,
     0x25e617a300bbca9c, 0xa0ec7f4233957323},
    {0x23bd3235db555408, 0x5bf1a66c84ebc206, 0x6f7191d8af47e744,
     0x3dfa3d3761b6316e, 0xa527c2ed81f5d811},
    {0xca138ee03e381ca3, 0xa388b63329d4eb53, 0xd0920f6a4c39b31e,
     0xbe4578ad97aea7be, 0xa9516932de2d5773},
    {0x0c7634647b2300e7, 0x7753b3c85b324a78, 0x839e04578161ccf7,
     0x4d552f811cd40845, 0xad6a0261acf967d9},
    {0xe7b876206debac98, 0x8a0d175b8baafa2b, 0x40f343267298b62d,
     0xc9e3b39803f2f6af, 0xb17217f7d1cf79ab},
};

/* r = r + 2*atanh(a/b) for 3a <= b, from the given number of terms of
 * 2 * (a/b)^(2j+1) / (2j+1). Each step rounds down. */
static inline void asif_m64_two_atanh(uint64_t *r, uint64_t a, uint64_t b, asif_m64_size terms,
                                      asif_m64_size n) {
    asif_m64_size f = n - 2;
    uint64_t *t = asif_m64_limbs(n);
    uint64_t *w = asif_m64_limbs(n);
    uint64_t *u = asif_m64_limbs(n);
    uint64_t *p = asif_m64_limbs(2 * f);
    t[f] = 2 * a;
    asif_m64_div_limb(t, n, b);
    /* w = (a/b)^2 */
    w[f] = a;
    asif_m64_div_limb(w, n, b);
    asif_m64_mul_limb(w, n, a);
    asif_m64_div_limb(w, n, b);
    for (asif_m64_size j = 0; j < terms; j++) {
        asif_m64_copy(u, t, n);
        asif_m64_div_size(u, n, 2 * j + 1);
        asif_m64_add(r, u, n);
        asif_m64_mul(p, t, w, f);
        for (asif_m64_size i = 0; i < f; i++) t[i] = p[i + f];
    }
    asif_m64_free(t);
    asif_m64_free(w);
    asif_m64_free(u);
    asif_m64_free(p);
}

/* r = ln(c/32) for 32 <= c <= 64 and r = 0 before. */
static inline void asif_m64_ln_ratio(uint64_t *r, uint64_t c, asif_m64_size n) {
    if (n == ASIF_M64_LN_START) {
        for (asif_m64_size i = 0; i < 5; i++) r[i] = ASIF_M64_LN[c - 32][i];
    } else {
        asif_m64_two_atanh(r, c - 32, c + 32, 21 * (n - 2), n);
    }
}

/* r = ln(M/2^57) for 2^57 <= M < 2^58 and r = 0 before. With c = floor(M/2^52) the rest of the
 * logarithm is 2*atanh((32M - c*2^57) / (32M + c*2^57)), whose argument is at most 1/65. */
static inline void asif_m64_ln_mantissa(uint64_t *r, uint64_t m, asif_m64_size n) {
    uint64_t c = m >> 52;
    asif_m64_ln_ratio(r, c, n);
    asif_m64_two_atanh(r, (m << 5) - (c << 57), (m << 5) + (c << 57), 16 * (n - 2) / 3 + 1, n);
}

/* Add v*c*d/2^s to the positive total, or to the negative one. */
static inline void asif_m64_ln_term(uint64_t *pos, uint64_t *neg, const uint64_t *v, uint64_t c,
                                    uint64_t d, uint32_t s, uint32_t minus, asif_m64_size n) {
    uint64_t *u = asif_m64_limbs(n);
    asif_m64_copy(u, v, n);
    asif_m64_mul_limb(u, n, c);
    asif_m64_mul_limb(u, n, d);
    asif_m64_shr(u, n, s);
    if (minus != 0) asif_m64_add(neg, u, n);
    else asif_m64_add(pos, u, n);
    asif_m64_free(u);
}

static inline uint64_t asif_m64_ln_abs(int e) {
    uint32_t u = (uint32_t)e;
    return (uint64_t)(e < 0 ? 0 - u : u);
}

/* 1 if y*ln(b) > ln(z), 2 if y*ln(b) < ln(z) and 0 if n limbs cannot tell. */
static inline uint64_t asif_m64_ln_try(uint32_t minus, uint64_t y, uint32_t s, uint64_t mb, int eb,
                                       uint64_t mz, int ez, asif_m64_size n) {
    uint64_t *pos = asif_m64_limbs(n);
    uint64_t *neg = asif_m64_limbs(n);
    uint64_t *two = asif_m64_limbs(n);
    uint64_t *b = asif_m64_limbs(n);
    uint64_t *z = asif_m64_limbs(n);
    asif_m64_ln_ratio(two, 64, n);
    asif_m64_ln_mantissa(z, mz, n);
    asif_m64_ln_term(pos, neg, z, 1, 1, 0, 1, n);
    asif_m64_ln_term(pos, neg, two, asif_m64_ln_abs(ez), 1, 0, ez >= 0 ? 1 : 0, n);
    if (mb == 0) {
        b[n - 2] = 1;
        asif_m64_ln_term(pos, neg, b, 1, y, s, minus, n);
    } else {
        asif_m64_ln_mantissa(b, mb, n);
        asif_m64_ln_term(pos, neg, b, 1, y, s, minus, n);
        asif_m64_ln_term(pos, neg, two, asif_m64_ln_abs(eb), y, s,
                         eb < 0 ? (minus == 0 ? 1 : 0) : minus, n);
    }
    uint64_t below = asif_m64_sub(pos, neg, n);
    /* A small difference of either sign has equal bits in the high limbs. */
    uint64_t same = 0 - below;
    uint64_t high = 0;
    for (asif_m64_size i = n / 3; i < n; i++) high |= pos[i] ^ same;
    asif_m64_free(pos);
    asif_m64_free(neg);
    asif_m64_free(two);
    asif_m64_free(b);
    asif_m64_free(z);
    return high == 0 ? 0 : 1 + below;
}

/* 1 if b^y > z, and 0 if b^y < z. It does not return if they are equal.
 * |y| = Y/2^s, with a minus sign if `minus` is not 0. z = mz/2^57 * 2^ez. b = mb/2^57 * 2^eb, or the
 * number e if mb = 0. */
static inline uint32_t asif_m64_ln_side(uint32_t minus, uint64_t y, uint32_t s, uint64_t mb,
                                        int eb, uint64_t mz, int ez) {
    for (asif_m64_size n = ASIF_M64_LN_START;; n = asif_m64_more(n)) {
        uint64_t side = asif_m64_ln_try(minus, y, s, mb, eb, mz, ez, n);
        if (side != 0) return side == 1;
    }
}

#endif
