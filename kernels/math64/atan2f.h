/* atan2(y, x) rounded once to binary32.
 *
 * For a = |x|, b = |y|, n = min(a, b) and d = max(a, b) the angle is atan(n/d), pi - atan(n/d),
 * pi/2 - atan(n/d) or pi/2 + atan(n/d). With the integer i for which i/4 is next to n/d,
 *   atan(n/d) = atan(i/4) + atan(T), T = (4n - i d)/(4d + i n), |T| <= 1/8.
 * Both parts of T are exact in binary64. So T has one rounding, and eight terms of the series of
 * the arctangent give the angle with an error below 11/16 * 2^-49 of its value.
 *
 * If the numbers 2^-49 below and above round to one binary32 number, that is the result. Otherwise
 * the angle is next to a midpoint, and the exact method of trig_side.h finds its side.
 *
 * That method would be slow for a tiny angle, which is just below b/a. The quotient of two binary32
 * numbers is a midpoint, or its distance to each midpoint is more than 2^-49 of its value. So below
 * 2^-25 the binary64 number before the rounded quotient lies on the same side of every midpoint as
 * the angle. */
#ifndef ASIF_MATH64_ATAN2F_H
#define ASIF_MATH64_ATAN2F_H

#include "trig_side.h"

/* atan(i/4), pi - atan(i/4), pi/2 - atan(i/4) and pi/2 + atan(i/4) for i = 0, ..., 4. */
static const double ASIF_M64_ATAN2_BASE[20] = {
    0.0, 0x1.f5b75f92c80ddp-3, 0x1.dac670561bb4fp-2, 0x1.4978fa3269ee1p-1, 0x1.921fb54442d18p-1,
    0x1.921fb54442d18p+1, 0x1.72c43f4b1650ap+1, 0x1.56c6e7397f5aep+1, 0x1.3fc176b7a8560p+1,
    0x1.2d97c7f3321d2p+1,
    0x1.921fb54442d18p+0, 0x1.5368c951e9cfdp+0, 0x1.1b6e192ebbe44p+0, 0x1.dac670561bb4fp-1,
    0x1.921fb54442d18p-1,
    0x1.921fb54442d18p+0, 0x1.d0d6a1369bd34p+0, 0x1.0468a8ace4df6p+1, 0x1.1b6e192ebbe44p+1,
    0x1.2d97c7f3321d2p+1,
};

/* t - t^3/3 + t^5/5 - ... - t^15/15, for |t| <= 1/8. */
static inline double asif_m64_atan_series(double t) {
    double s = t * t;
    double z = s * s;
    double p = fma(s, 0x1.999999999999ap-3, -0x1.5555555555555p-2);
    double q = fma(s, 0x1.c71c71c71c71cp-4, -0x1.2492492492492p-3);
    double r = fma(s, 0x1.3b13b13b13b14p-4, -0x1.745d1745d1746p-4);
    double e = fma(z, fma(z, fma(z, -0x1.1111111111111p-4, r), q), p);
    return fma(t * s, e, t);
}

/* atan2(b, a), or atan2(b, -a) with `left`, for positive binary32 numbers. */
static inline double asif_m64_atan2_fast(double b, double a, uint32_t left) {
    uint32_t steep = (uint32_t)(a < b);
    double n = steep != 0 ? a : b;
    double d = steep != 0 ? b : a;
    double m = 8.0 * n;
    uint32_t i = (uint32_t)(d < m) + (uint32_t)(3.0 * d < m) + (uint32_t)(5.0 * d < m) +
                 (uint32_t)(7.0 * d < m);
    double c = (double)i;
    double u = 4.0 * n;
    double v = c * d;
    double t = (steep == left ? u - v : v - u) / (4.0 * d + c * n);
    return ASIF_M64_ATAN2_BASE[5 * (2 * steep + left) + i] + asif_m64_atan_series(t);
}

/* The code of the same angle in binary32, which is c or c + 1. Only a wrong c is above pi, and the
 * exact step could run for years with it. */
static inline uint32_t asif_m64_atan2_slow(double b, double a, uint32_t left, uint32_t c) {
    if (c >= 0x40490fdb) return c;
    uint64_t v = asif_m64_d2u(b);
    uint64_t u = asif_m64_d2u(a);
    uint32_t i = (uint32_t)(v >> 52);
    uint32_t j = (uint32_t)(u >> 52);
    uint32_t top = i < j ? j : i;
    /* The significands of 24 bits, and that of the midpoint. */
    v = ((v & 0xfffffffffffff) | 0x10000000000000) >> 29;
    u = ((u & 0xfffffffffffff) | 0x10000000000000) >> 29;
    uint64_t m = 2 * (uint64_t)((c & 0x7fffff) | 0x800000) + 1;
    uint32_t above = asif_m64_atan2_above(v, top - i, u, top - j, left, m, 151 - (c >> 23));
    return c + above;
}

/* The code of the same angle if one of the arguments is a zero or an infinity. */
static inline uint32_t asif_m64_atan2_edge(uint32_t b, uint32_t a, uint32_t left) {
    if (b == 0x7f800000 && a == 0x7f800000) return left != 0 ? 0x4016cbe4 : 0x3f490fdb;
    if (b == 0 || a == 0x7f800000) return left != 0 ? 0x40490fdb : 0;
    return 0x3fc90fdb;
}

static inline float as_if_atan2f_cr(float y, float x) {
    uint32_t b = asif_m64_f2u(y) & 0x7fffffff;
    uint32_t a = asif_m64_f2u(x) & 0x7fffffff;
    uint32_t sign = asif_m64_f2u(y) & 0x80000000;
    uint32_t left = asif_m64_f2u(x) >> 31;
    if (b - 1 >= 0x7f7fffff || a - 1 >= 0x7f7fffff) {
        if (b > 0x7f800000 || a > 0x7f800000) return asif_m64_u2f(0x7fc00000);
        return asif_m64_u2f(asif_m64_atan2_edge(b, a, left) | sign);
    }
    double v = (double)asif_m64_u2f(b);
    double u = (double)asif_m64_u2f(a);
    double d = asif_m64_atan2_fast(v, u, left);
    /* The factors are 1 - 2^-49 and 1 + 2^-49. */
    uint32_t c = asif_m64_f2u((float)(d * 0x1.ffffffffffffp-1));
    if (c == asif_m64_f2u((float)(d * 0x1.0000000000008p+0))) return asif_m64_u2f(c | sign);
    if (d < 0x1p-25)
        return asif_m64_u2f(
            asif_m64_f2u((float)asif_m64_u2d(asif_m64_d2u(v / u) - 1)) | sign);
    uint32_t r = asif_m64_atan2_slow(v, u, left, c);
    return asif_m64_u2f(r | sign);
}

#endif
