#ifndef AS_IF_DIVIDE_ORACLE_H
#define AS_IF_DIVIDE_ORACLE_H

#include <stdint.h>

/* Independent integer reference. Normalize the inputs, divide the
 * significands and round the quotient using its exact remainder. A
 * subnormal result moves the missing exponent into the divisor first. */
struct format {
    unsigned width, frac;
    int bias;
    uint64_t sign, inf;
};

static const struct format formats[] = {
    {16, 10, 15, 0x8000, 0x7c00}, {16, 7, 127, 0x8000, 0x7f80},
    {32, 23, 127, 0x80000000, 0x7f800000},
    {64, 52, 1023, UINT64_C(1) << 63, UINT64_C(0x7ff) << 52},
};

struct normal { uint64_t m; int e; };

/* Positive, finite input. e includes the interchange bias. */
static inline struct normal normalize(struct format f, uint64_t a) {
    uint64_t n = UINT64_C(1) << f.frac;
    if (a >= n) return (struct normal){n | (a & (n - 1)), (int)(a >> f.frac)};
    int shift = (int)f.frac - (63 - __builtin_clzll(a));
    return (struct normal){a << shift, 1 - shift};
}

/* n <= num / den < 2n. All products fit 106 bits; den after
 * gradual-underflow alignment fits 107 bits even for binary64. */
static inline uint64_t round_ratio(struct format f, __uint128_t num,
                                   __uint128_t den, int e) {
    if (e > 2*f.bias) return f.inf;
    if (e < -(int)f.frac) return 0;
    if (e < 1) {
        den <<= 1 - e;
        e = 1;
    }
    uint64_t q = (uint64_t)(num / den);
    __uint128_t r = num - q*den;
    q += r > den-r || (r == den-r && (q & 1));
    return ((uint64_t)(e-1) << f.frac) + q;
}

static inline uint64_t quotient(struct format f, uint64_t x, uint64_t y) {
    uint64_t s = (x ^ y) & f.sign;
    x &= f.sign - 1;
    y &= f.sign - 1;
    if (x > f.inf || y > f.inf || (x == y && (x == 0 || x == f.inf)))
        return f.inf + (UINT64_C(1) << (f.frac-1));
    if (x == f.inf || !y) return s | f.inf;
    if (!x || y == f.inf) return s;
    struct normal a = normalize(f, x), b = normalize(f, y);
    int below = a.m < b.m;
    return s | round_ratio(f, (__uint128_t)a.m << (f.frac + below), b.m,
                           a.e - b.e + f.bias - below);
}

/* Used to construct difficult inputs close to a comparison boundary. */
static inline uint64_t product(struct format f, uint64_t x, uint64_t y) {
    uint64_t s = (x ^ y) & f.sign;
    x &= f.sign-1;
    y &= f.sign-1;
    if (x > f.inf || y > f.inf || (x == f.inf && !y) || (!x && y == f.inf))
        return f.inf + (UINT64_C(1) << (f.frac-1));
    if (x == f.inf || y == f.inf) return s | f.inf;
    if (!x || !y) return s;
    struct normal a = normalize(f, x), b = normalize(f, y);
    __uint128_t z = (__uint128_t)a.m * b.m;
    int carry = (int)(z >> (2*f.frac + 1));
    return s | round_ratio(f, z, UINT64_C(1) << (f.frac + carry),
                           a.e + b.e - f.bias + carry);
}

/* Promote a binary32 result to binary64, using integer normalization.
 * Only NaN classification matters in a comparison. */
static inline uint64_t extend32(uint32_t x) {
    const struct format f = formats[2], g = formats[3];
    uint64_t sign = (x & f.sign) << 32;
    x &= f.sign - 1;
    if (x >= f.inf) return sign | (g.inf + (x > f.inf));
    if (!x) return sign;
    struct normal a = normalize(f, x);
    uint64_t exponent = (uint64_t)(a.e + g.bias - f.bias - 1);
    return sign | ((exponent << g.frac) + (a.m << (g.frac - f.frac)));
}

static inline int ordered_gt(struct format f, uint64_t x, uint64_t y) {
    uint64_t a = x & (f.sign-1), b = y & (f.sign-1);
    if (a > f.inf || b > f.inf || (!a && !b)) return 0;
    if ((x ^ y) & f.sign) return !(x & f.sign);
    return x & f.sign ? a < b : a > b;
}

static inline uint64_t draw(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return *state = x;
}

static inline uint64_t edge(struct format f, unsigned j) {
    uint64_t n = UINT64_C(1) << f.frac, one = n * f.bias;
    uint64_t e[] = {0, 1, 2, 3, n-1, n, n+1, one-1, one, one+1,
                    f.inf-2, f.inf-1, f.inf, f.inf+1, f.inf+n/2, f.sign-1};
    return (j & 16 ? f.sign : 0) | e[j & 15];
}
#endif
