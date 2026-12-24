/* The common part of sin and cos: the angle modulo a quarter turn. */
#ifndef ASIF_MATH64_TRIG_REDUCE_H
#define ASIF_MATH64_TRIG_REDUCE_H

#include "trig_core.h"

/* pi/2 in two parts. */
#define ASIF_M64_HALF_PI_HI 0x1.921fb54442d18p+0
#define ASIF_M64_HALF_PI_LO 0x1.1a62633145c07p-54

/* 2^-128 * 2/pi, highest limb first. Written by tests/kernels/math64/trig_table.py. */
static const uint64_t ASIF_M64_TWO_OVER_PI[21] = {
    0x0000000000000000, 0x0000000000000000, 0xa2f9836e4e441529, 0xfc2757d1f534ddc0,
    0xdb6295993c439041, 0xfe5163abdebbc561, 0xb7246e3a424dd2e0, 0x06492eea09d1921c,
    0xfe1deb1cb129a73e, 0xe88235f52ebb4484, 0xe99c7026b45f7e41, 0x3991d639835339f4,
    0x9c845f8bbdf9283b, 0x1ff897ffde05980f, 0xef2f118b5a0a6d1f, 0x6d367ecf27cb09b7,
    0x4f463f669e5fea2d, 0x7527bac7ebe5f17b, 0x3d0739f78a5292ea, 0x6bfb5fb11f8d5d08,
    0x56033046fc7b6bab,
};

/* 64 bits of this number, from the bit 64 i + s after the point, for s < 64. */
static inline uint64_t asif_m64_turn_bits(uint32_t i, uint32_t s) {
    return ASIF_M64_TWO_OVER_PI[i] << s | ASIF_M64_TWO_OVER_PI[i + 1] >> 1 >> (63 - s);
}

/* The angle pi j/512 + r.hi + r.lo, and a number of quarter turns modulo 4. */
typedef struct asif_m64_angle {
    asif_m64_dd r;
    uint32_t j;
    uint32_t q;
} asif_m64_angle;

/* The angle t in the first quarter turn with |sin(x)| = sin(t), or |cos(x)| = sin(t), for the
 * number x >= 2^-27 with the code u.
 *
 * x * 2/pi modulo 4 is m * w modulo 2^192 in units of 2^-190, where x = m * 2^(e - 1075) and w is a
 * window of 192 bits of 2/pi. The bits before the window only add multiples of 4, and those after it
 * less than 2^-137. No x is closer than 2^-64 to a multiple of a quarter turn, in quarter turns. */
static inline asif_m64_angle asif_m64_quarter_turns(uint32_t cosine, uint64_t u) {
    uint64_t m = (u & 0xfffffffffffff) | 0x10000000000000;
    uint32_t p = (uint32_t)(u >> 52) - 949;
    uint32_t i = p / 64;
    uint32_t s = p % 64;
    unsigned __int128 b = (unsigned __int128)m * asif_m64_turn_bits(i + 2, s);
    unsigned __int128 c = (unsigned __int128)m * asif_m64_turn_bits(i + 1, s) + (uint64_t)(b >> 64);
    uint64_t t = m * asif_m64_turn_bits(i, s) + (uint64_t)(c >> 64);
    uint32_t q = (uint32_t)(t >> 62) + cosine;
    /* The fraction v of the quarter turn, or 1 - v, as 190 bits. */
    uint64_t flip = (q & 1) != 0 ? 0xffffffffffffffff : 0;
    uint64_t t2 = (t ^ flip) & 0x3fffffffffffffff;
    uint64_t t1 = (uint64_t)c ^ flip;
    uint64_t t0 = (uint64_t)b ^ flip;
    /* It is j/256 and a rest, which three doubles hold. Only the last one is rounded. */
    uint64_t j = (t2 + 0x20000000000000) >> 54;
    double x = (double)(int64_t)(t2 - (j << 54)) * 0x1p-62;
    double y = (double)(t1 >> 32) * 0x1p-94;
    double z = (double)(t1 << 32 | t0 >> 32) * 0x1p-158;
    asif_m64_dd v = asif_m64_fast_two_sum(x, y);
    asif_m64_dd d = asif_m64_fast_two_sum(v.hi, v.lo + z);
    asif_m64_dd h = asif_m64_two_prod(d.hi, ASIF_M64_HALF_PI_HI);
    double l = fma(d.hi, ASIF_M64_HALF_PI_LO, fma(d.lo, ASIF_M64_HALF_PI_HI, h.lo));
    return (asif_m64_angle){{h.hi, l}, (uint32_t)j, q & 3};
}

/* The code nearest to |sin(x)|, or to |cos(x)|, which is c or c + 1, for the number x with the code
 * u. The value is never the midpoint between them. For c below 1 the midpoint has fewer than 2^11 bits
 * after the point. A wrong c could ask for 2^32, and the exact step would run for years. */
static inline __attribute__((noinline)) uint64_t asif_m64_trig_near(uint32_t cosine, uint64_t u,
                                                                    uint64_t c) {
    uint32_t e = (uint32_t)(u >> 52);
    uint64_t m = (u & 0xfffffffffffff) | 0x10000000000000;
    asif_m64_point z = asif_m64_mid(c);
    uint32_t side = asif_m64_trig_above(cosine, m, e > 1022 ? e - 1022 : 0, e > 1022 ? 0 : 1022 - e,
                                        z.m >> 10, (uint32_t)(-10 - z.e) & 2047);
    return c + side;
}

#endif
