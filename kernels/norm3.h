#ifndef AS_IF_NORM3_H
#define AS_IF_NORM3_H

// Compare RN32(sqrt(x²+y²+z²)) with a binary32 threshold. Each bit is an
// ordered < or <= result. IEEE RN-even, gradual underflow, masked traps,
// no reassociation, flags and errno unobserved. Infinity dominates NaN.
// See AsIf/Optimizations/{SplitNorm,Residual3}.lean for the arithmetic.
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

enum as_if_norm3_kind { AS_IF_NORM3_NONE, AS_IF_NORM3_FINITE_CUT, AS_IF_NORM3_ORDERED };
typedef struct {
    double cut; // Exact squared midpoint, including the overflow boundary.
    enum as_if_norm3_kind kind;
    bool closed;
} as_if_norm3_plan;

static inline uint32_t as_if_norm3_word(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof u);
    return u;
}

static inline float as_if_norm3_value(uint32_t u) {
    float x;
    memcpy(&x, &u, sizeof x);
    return x;
}

static inline as_if_norm3_plan as_if_norm3_prepare(float radius, bool inclusive) {
    as_if_norm3_plan p = {0, AS_IF_NORM3_NONE, false};
    const uint32_t inf = 0x7f800000u;
    uint32_t r = as_if_norm3_word(radius);
    if (r == 0x80000000u) r = 0;
    if (r > inf || (r == 0 && !inclusive)) return p;
    if (r == inf && inclusive) {
        p.kind = AS_IF_NORM3_ORDERED;
        return p;
    }
    // Reduce both comparisons to H <= i. At equality with the exact
    // midpoint, the lower float wins precisely when its low bit is zero.
    uint32_t i = r - (uint32_t)!inclusive;
    uint32_t e = i >> 23;
    uint64_t h = (uint64_t)((e ? e : 1) + 872u) << 52;
    double half;
    memcpy(&half, &h, sizeof half);
    double m = (double)as_if_norm3_value(i) + half;
    p.cut = m * m;
    p.closed = !(i & 1);
    p.kind = AS_IF_NORM3_FINITE_CUT;
    return p;
}

static inline bool as_if_norm3_special(as_if_norm3_plan p, float x, float y, float z) {
    if (p.kind == AS_IF_NORM3_NONE) return false;
    const uint32_t inf = 0x7f800000u;
    uint32_t a = as_if_norm3_word(x) & 0x7fffffffu;
    uint32_t b = as_if_norm3_word(y) & 0x7fffffffu;
    uint32_t c = as_if_norm3_word(z) & 0x7fffffffu;
    return a == inf || b == inf || c == inf || (a < inf && b < inf && c < inf);
}

static inline bool as_if_norm3_split(as_if_norm3_plan p, float x, float y, float z) {
    if (p.kind != AS_IF_NORM3_FINITE_CUT) return as_if_norm3_special(p, x, y, z);
    double X = (double)x * x, Y = (double)y * y, Z = (double)z * z;
    double t = X + Y, d = p.cut - Z;
    // Unequal rounded values decide by monotonicity alone. This also
    // rejects every nonfinite input at a finite squared boundary.
    if (t != d) return t < d;
    // The tie implies 0 <= d, hence Z <= cut. Recover both errors
    // with FastTwoSum, ordering only the first pair.
    double hi = X < Y ? Y : X, lo = X < Y ? X : Y;
    double r = lo - (t - hi), c = (p.cut - d) - Z;
    return p.closed ? r <= c : r < c;
}

static inline bool as_if_norm3_sorted(as_if_norm3_plan p, float x, float y, float z) {
    if (p.kind != AS_IF_NORM3_FINITE_CUT) return as_if_norm3_special(p, x, y, z);
    // Sort by magnitude as integers so that NaNs always reach the first
    // subtraction. This order is essential for the two rounded residuals.
    uint32_t a = as_if_norm3_word(x) & 0x7fffffffu;
    uint32_t b = as_if_norm3_word(y) & 0x7fffffffu;
    uint32_t c = as_if_norm3_word(z) & 0x7fffffffu;
    uint32_t hi = a > b ? a : b, lo = a < b ? a : b;
    double large = as_if_norm3_value(hi > c ? hi : c);
    double small = as_if_norm3_value(lo < c ? lo : c);
    double middle = as_if_norm3_value(c > hi ? hi : (c < lo ? lo : c));
    double d = (p.cut - large * large) - middle * middle;
    return p.closed ? small * small <= d : small * small < d;
}

#endif
