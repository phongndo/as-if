#ifndef AS_IF_RMS_CUT_H
#define AS_IF_RMS_CUT_H

/* Exact comparison preimages, for nonnegative magnitude encodings up
 * through +infinity and a positive finite divisor. Both source operations
 * use IEEE nearest-even rounding with gradual underflow. No FP operations
 * here. See AsIf/Float/Dyadic.lean and AsIf/Optimizations/RMS.lean. */
#include <stdint.h>

struct rms_format {
    unsigned p, q, w;
    uint64_t inf;
};

static const struct rms_format rms32 = {23, 149, 64, UINT64_C(0x7f800000)};
static const struct rms_format rms64 = {52, 1074, 128, UINT64_C(0x7ff0000000000000)};

static inline uint64_t rms_mant(struct rms_format f, uint64_t x) {
    uint64_t n = UINT64_C(1) << f.p;
    return (x >= n ? n : 0) + (x & (n-1));
}

static inline unsigned rms_shift(struct rms_format f, uint64_t x) {
    unsigned e = (unsigned)(x >> f.p);
    return e ? e-1 : 0;
}

/* Largest finite code at or below z * 2^(a-b) in subnormal units.
 * With strict=1, z must be positive and an exact tie is excluded. */
static inline uint64_t rms_encode(struct rms_format f, __uint128_t z, unsigned a,
                                  unsigned b, int strict) {
    if (z == 0) return 0;
    uint64_t hi = (uint64_t)(z >> 64);
    unsigned log = hi ? 127u - __builtin_clzll(hi) : 63u - __builtin_clzll((uint64_t)z);
    unsigned e = log+a > b+f.p ? log+a-(b+f.p) : 0;
    __uint128_t m;
    int sticky;
    if (b+e <= a) {
        m = z << (a-(b+e));
        sticky = 0;
    } else if (b+e-a >= f.w) {
        m = 0;
        sticky = 1;
    } else {
        unsigned r = b+e-a;
        m = z >> r;
        sticky = (m << r) != z;
    }
    __uint128_t k = ((__uint128_t)e << f.p) + m - (strict && !sticky);
    return k < f.inf ? (uint64_t)k : f.inf-1;
}

static inline uint64_t rms_root_cut(struct rms_format f, uint64_t y) {
    if (y >= f.inf-1) return y;
    uint64_t m = rms_mant(f, y);
    return rms_encode(f, (__uint128_t)m*(m+1), 2*rms_shift(f, y), f.q, 0);
}

static inline uint64_t rms_div_cut(struct rms_format f, uint64_t d, uint64_t i) {
    if (i == f.inf) return f.inf;
    __uint128_t z = (__uint128_t)rms_mant(f, d) * (2*rms_mant(f, i)+1);
    return rms_encode(f, z, rms_shift(f, d)+rms_shift(f, i), f.q+1, i & 1);
}

static inline uint64_t rms_threshold(struct rms_format f, uint64_t d, uint64_t y) {
    return rms_div_cut(f, d, rms_root_cut(f, y));
}

#endif
