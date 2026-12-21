#ifndef AS_IF_ORDERED_SQ_H
#define AS_IF_ORDERED_SQ_H

// Left fold a = fmaf(x[i], x[i], a) in increasing address order.
// IEEE binary32, RN-even, gradual underflow, traps masked. Return the
// exact result word (NaN class only for NaNs). Flags, errno, intermediate
// results and reads from immutable ordinary memory are unobserved.
// Compile with strict values, no reassociation. The caller chooses an ISA
// supported by the executing CPU. No alignment beyond float is required.
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(__FAST_MATH__) || __FINITE_MATH_ONLY__
#error "The ordered sum requires IEEE values and preserved operation order"
#endif

#define AS_IF_SQ_INLINE static inline __attribute__((always_inline))
enum { AS_IF_SQ_N = 1u << 23 };
enum as_if_sq_mode {
    AS_IF_SQ_SINGLE, // The exponent rules out ties.
    AS_IF_SQ_CHECK,  // Reject the entire block at a possible tie.
    AS_IF_SQ_PACK    // Count the corrections with a parity scan.
};

AS_IF_SQ_INLINE uint32_t as_if_sq_bits(float a) {
    uint32_t u;
    memcpy(&u, &a, sizeof u);
    return u;
}

AS_IF_SQ_INLINE float as_if_sq_float(uint32_t u) {
    float a;
    memcpy(&a, &u, sizeof a);
    return a;
}

AS_IF_SQ_INLINE float as_if_sq_serial(const float *x, size_t n, float a) {
    for (size_t i = 0; i < n; ++i) a = fmaf(x[i], x[i], a);
    return a;
}

#if defined(__x86_64__) && defined(__AVX2__) && defined(__FMA__) && defined(__PCLMUL__) && defined(__POPCNT__) && \
    !defined(AS_IF_SQ_PORTABLE)
#include <immintrin.h>
#define AS_IF_SQ_X86 1
AS_IF_SQ_INLINE uint64_t as_if_sq_prefix(uint64_t t) {
    __m128i p = _mm_clmulepi64_si128(_mm_cvtsi64_si128((long long)t), _mm_set1_epi32(-1), 0);
    return (uint64_t)_mm_cvtsi128_si64(p);
}

AS_IF_SQ_INLINE int as_if_sq_env(void) {
    return (_mm_getcsr() & 0xffc0u) == 0x1f80u;
}
#else
#define AS_IF_SQ_X86 0
AS_IF_SQ_INLINE uint64_t as_if_sq_prefix(uint64_t t) {
    for (unsigned i = 1; i < 64; i *= 2) t ^= t << i;
    return t;
}

// The portable control requires the caller to supply the stated environment.
AS_IF_SQ_INLINE int as_if_sq_env(void) { return 1; }
#endif

// The lower integer at a halfway square is divisible by four. Each
// halfway lane therefore adds one unit exactly on an odd incoming state,
// then resets parity to even. Other lanes toggle parity iff t_i is set.
// AsIf.Optimizations.AnchorScan.act_mod and AnchorPacked.packed_eq.
AS_IF_SQ_INLINE uint64_t as_if_sq_active(uint64_t t, uint64_t resets, uint32_t j) {
    uint64_t p = as_if_sq_prefix(t);
    return resets & (p ^ (~resets + 2 * (p & resets) + (j & 1)));
}

AS_IF_SQ_INLINE uint32_t as_if_sq_finish(uint32_t q, uint64_t t, uint64_t odd,
                                         uint32_t j, unsigned n) {
    // n in 1..64 here. Only lanes with both result words even can reset.
    uint64_t resets = ~(t | odd) & (UINT64_MAX >> (64 - n));
    return q + (uint32_t)__builtin_popcountll(as_if_sq_active(t, resets, j));
}

// Internal blocks use n = 16, 64 or 128. PACK is limited to 64. The
// accumulator is B+j in word space, 0 <= j < N, B the nonnegative finite
// exponent field. For each independent square probe at B, cap its result
// word at B+N before reducing modulo 2^32. A single saturated lane forces
// rejection. In particular this rejects a NaN of either sign or infinity.
// Only q < N authorizes an update. See AnchorPacked.block32 and fast32.
#if AS_IF_SQ_X86
#include "x86_64/ordered_sq.h"
#else
#define AS_IF_SQ_ISA "portable"
AS_IF_SQ_INLINE uint32_t as_if_sq_block(const float *x, unsigned n, uint32_t b,
                                        uint32_t j, enum as_if_sq_mode mode) {
    const uint32_t limit = b + AS_IF_SQ_N;
    uint32_t q = j - n * b;
    uint64_t t = 0, odd = 0;
    for (unsigned i = 0; i < n; ++i) {
        uint32_t r = as_if_sq_bits(fmaf(x[i], x[i], as_if_sq_float(b)));
        q += r < limit ? r : limit;
        if (mode == AS_IF_SQ_SINGLE) continue;
        uint32_t o = as_if_sq_bits(fmaf(x[i], x[i], as_if_sq_float(b + 1)));
        if (mode == AS_IF_SQ_CHECK) {
            if (!((r | o) & 1)) return AS_IF_SQ_N;
        } else {
            t |= (uint64_t)(r & 1) << i;
            odd |= (uint64_t)(o & 1) << i;
        }
    }
    return mode == AS_IF_SQ_PACK ? as_if_sq_finish(q, t, odd, j, n) : q;
}
#endif

// Try consecutive blocks of one width at a fixed exponent. At the first
// rejection, leave the position and j untouched for a narrower retry.
AS_IF_SQ_INLINE void as_if_sq_consume(const float *x, size_t n, size_t *i, uint32_t b,
                                      uint32_t *j, unsigned width, enum as_if_sq_mode mode) {
    while (n - *i >= width) {
        uint32_t q = as_if_sq_block(x + *i, width, b, *j, mode);
#ifdef AS_IF_SQ_VISIT
        AS_IF_SQ_VISIT(*i, width, mode, b, *j, q);
#endif
        if (q >= AS_IF_SQ_N) break;
        *j = q;
        *i += width;
    }
}

static inline float as_if_ordered_sq(const float *x, size_t n, float a) {
    if (n < 160 || !as_if_sq_env()) return as_if_sq_serial(x, n, a);
    // Near zero the exponent typically changes rapidly.
    size_t i = 32;
    a = as_if_sq_serial(x, i, a);
    while (n - i >= 16) {
        uint32_t u = as_if_sq_bits(a);
        uint32_t b = u & ~(AS_IF_SQ_N - 1u), j = u - b;
        if (b >= 0x7f800000u) break; // Negative, infinity or NaN.
        if (b && !(b & AS_IF_SQ_N)) {
            as_if_sq_consume(x, n, &i, b, &j, 128, AS_IF_SQ_SINGLE);
            as_if_sq_consume(x, n, &i, b, &j, 64, AS_IF_SQ_SINGLE);
            as_if_sq_consume(x, n, &i, b, &j, 16, AS_IF_SQ_SINGLE);
        } else {
            as_if_sq_consume(x, n, &i, b, &j, 128, AS_IF_SQ_CHECK);
            as_if_sq_consume(x, n, &i, b, &j, 64, AS_IF_SQ_PACK);
            as_if_sq_consume(x, n, &i, b, &j, 16, AS_IF_SQ_PACK);
        }
        a = as_if_sq_float(b + j);
        if (n - i >= 16) {
            a = as_if_sq_serial(x + i, 16, a);
            i += 16;
        }
    }
    return as_if_sq_serial(x + i, n - i, a);
}
#undef AS_IF_SQ_INLINE
#endif
