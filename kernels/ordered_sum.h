#ifndef AS_IF_ORDERED_SUM_H
#define AS_IF_ORDERED_SUM_H

// Return the binary32 narrowing of a left-to-right binary64 fold from
// +0. Dot products expose two different contracts for product precision.
// IEEE binary32/64, RN-even, gradual underflow, traps masked, no excess
// precision or reassociation. NaNs by class. Flags, errno, intermediates
// and extra loads are unobserved. Arrays are immutable and may alias.
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <string.h>

#if defined(__FAST_MATH__) || __FINITE_MATH_ONLY__ || FLT_EVAL_METHOD != 0
#error "Ordered reductions require IEEE operation order and precision"
#endif

#define AS_IF_SIGNED_INLINE static inline __attribute__((always_inline))

// Prefer two hardware FMAs when available. Otherwise share one rounded
// product between subtraction and addition. SignedFinite.Instructions
// permits either endpoint to contract. The mask allows exact path tests
// with -ffp-contract=off, bit 0 selects the low endpoint and bit 1 high.
#ifndef AS_IF_SIGNED_FMA
#if defined(__FMA__) || defined(__ARM_FEATURE_FMA) || defined(FP_FAST_FMA)
#define AS_IF_SIGNED_FMA 3
#else
#define AS_IF_SIGNED_FMA 0
#endif
#endif

enum as_if_summand { AS_IF_INPUT, AS_IF_FLOAT_PRODUCT, AS_IF_WIDE_PRODUCT };

AS_IF_SIGNED_INLINE double as_if_signed_term(enum as_if_summand op, const float *x,
                                             const float *y, uint32_t i) {
    if (op == AS_IF_INPUT) return (double)x[i];
    if (op == AS_IF_FLOAT_PRODUCT) return (double)(x[i] * y[i]);
    return (double)x[i] * (double)y[i];
}

AS_IF_SIGNED_INLINE double as_if_signed_serial(enum as_if_summand op, const float *x,
                                               const float *y, uint32_t n) {
    double s = 0;
    for (uint32_t i = 0; i < n; ++i) s += as_if_signed_term(op, x, y, i);
    return s;
}

struct as_if_signed_pair {
    double sum, norm;
};

// One pass over the inputs. Keep the 1-norm in float for binary32
// summands. For exact products of two floats, narrowing the product
// could overflow, underflow or bias the norm downwards. Use double.
AS_IF_SIGNED_INLINE struct as_if_signed_pair as_if_signed_tree(
    enum as_if_summand op, const float *x, const float *y, uint32_t n) {
    double s[32] = {0}, w[32] = {0};
    float m[32] = {0};
    const int wide = op == AS_IF_WIDE_PRODUCT;
    uint32_t i = 0;
    for (; n - i >= 32; i += 32) {
#pragma GCC unroll 32
        for (unsigned j = 0; j < 32; ++j) {
            double t = as_if_signed_term(op, x, y, i + j);
            s[j] += t;
            if (wide) w[j] += fabs(t);
            else m[j] += fabsf((float)t);
        }
    }
#pragma GCC unroll 5
    for (unsigned k = 16; k; k /= 2) {
#pragma GCC unroll 16
        for (unsigned j = 0; j < k; ++j) {
            s[j] += s[k + j];
            if (wide) w[j] += w[k + j];
            else m[j] += m[k + j];
        }
    }
    double a = s[0], u = w[0];
    float v = m[0];
    for (; i < n; ++i) {
        double t = as_if_signed_term(op, x, y, i);
        a += t;
        if (wide) u += fabs(t);
        else v += fabsf((float)t);
    }
    struct as_if_signed_pair r = {a, wide ? u : (double)v};
    return r;
}

AS_IF_SIGNED_INLINE int as_if_signed_length(enum as_if_summand op, uint32_t n) {
    return n >= 32 && (op == AS_IF_WIDE_PRODUCT || n <= (1u << 26));
}

// Precondition for this internal test: r is the pair for the same
// summands. In the mixed case its norm is an exactly widened float.
// SignedGuard.independent, SignedMixed.independent, SignedFinite.certified.
AS_IF_SIGNED_INLINE int as_if_signed_guard(enum as_if_summand op,
                                           struct as_if_signed_pair r, uint32_t n, float *out) {
    if (!as_if_signed_length(op, n)) return 0;
    uint64_t d = n - 1;
    double c;
    if (op == AS_IF_WIDE_PRODUCT) {
        uint64_t u;
        memcpy(&u, &r.norm, sizeof u);
        if (u < UINT64_C(0x0010000000000000) || u >= UINT64_C(0x7ff0000000000000) - d) return 0;
        c = (double)d * 0x1p-52;
    } else {
        if (!(r.norm >= 0x1p-126 && r.norm < 0x1p128)) return 0;
        // d * (1 + d * 2^-24) * 2^-52. Integer product below 2^53.
        c = (double)(d * (UINT64_C(16777216) + d)) * 0x1p-76;
    }
    float lo = (float)(AS_IF_SIGNED_FMA & 1 ? fma(-c, r.norm, r.sum) : r.sum - c * r.norm);
    float hi = (float)(AS_IF_SIGNED_FMA & 2 ? fma(c, r.norm, r.sum) : r.sum + c * r.norm);
    if (lo != hi || lo == 0) return 0;
    *out = hi;
    return 1;
}

AS_IF_SIGNED_INLINE float as_if_signed_reduce(enum as_if_summand op, const float *x,
                                               const float *y, uint32_t n) {
    float result;
    if (as_if_signed_length(op, n) &&
        as_if_signed_guard(op, as_if_signed_tree(op, x, y, n), n, &result)) return result;
    return (float)as_if_signed_serial(op, x, y, n);
}

static inline float as_if_ordered_sum(const float *x, uint32_t n) {
    return as_if_signed_reduce(AS_IF_INPUT, x, 0, n);
}

// Round products to binary32 before accumulation.
static inline float as_if_ordered_dot(const float *x, const float *y, uint32_t n) {
    return as_if_signed_reduce(AS_IF_FLOAT_PRODUCT, x, y, n);
}

// Widen both factors before multiplication.
static inline float as_if_ordered_dot_wide(const float *x, const float *y, uint32_t n) {
    return as_if_signed_reduce(AS_IF_WIDE_PRODUCT, x, y, n);
}

#undef AS_IF_SIGNED_INLINE
#endif
