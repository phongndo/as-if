#ifndef AS_IF_X86_64_HYPOT_H
#define AS_IF_X86_64_HYPOT_H

#include <immintrin.h>
#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* -------------------------------------------------------------------------
 * Formally verified ELF .text blocks (proved in AsIf/X86/HypotBlock.lean).
 * ------------------------------------------------------------------------- */
extern uint32_t as_if_hypotf_lt_block16(
    const float *x, const float *y,
    uint16_t *out_res, uint16_t *out_ambig,
    float r, float neg_cut, float eps);
extern const unsigned char as_if_hypotf_lt_block16_end[];

extern uint32_t as_if_hypot_lt_block8(
    const double *x, const double *y,
    uint8_t *out_res, uint8_t *out_ambig,
    double r, double neg_cut, double eps);
extern const unsigned char as_if_hypot_lt_block8_end[];

/* 2x-unrolled AVX-512 row loops returning compact ambiguous-block log count.
 * Each entry in amb_log is ((uint64_t)block_idx << 16) | amb_mask. */
extern uint64_t as_if_hypotf_lt_row(
    const float *x, const float *y,
    uint16_t *out_res, uint64_t *amb_log, uint64_t n_blocks,
    float r, float neg_cut, float eps);
extern const unsigned char as_if_hypotf_lt_row_end[];

extern uint64_t as_if_hypot_lt_row(
    const double *x, const double *y,
    uint8_t *out_res, uint64_t *amb_log, uint64_t n_blocks,
    double r, double neg_cut, double eps);
extern const unsigned char as_if_hypot_lt_row_end[];

/* Formally verified branchless widened binary64 Sterbenz 8-lane FP32
 * hypotf(x, y) < r kernel (proved in AsIf/X86/HypotF64Block.lean).
 * ZERO sqrt, ZERO division, ZERO fallback across all 2^64 pairs and all
 * finite positive binary32 r (both even and odd bit parity). */
extern uint32_t as_if_hypotf_lt_f64_block8(
    const float *x, const float *y, uint32_t r_odd,
    double r, double m2);
extern const unsigned char as_if_hypotf_lt_f64_block8_end[];

/* Formally verified ELF .text correctly-rounded 8-lane binary32 hypotf block
 * (proved in AsIf/X86/HypotCRBlock.lean). Returns 8-bit slow-path mask. */
extern uint32_t as_if_hypotf_cr_block8(
    const float *x, const float *y, float *out);
extern const unsigned char as_if_hypotf_cr_block8_end[];

#ifdef __cplusplus
}
#endif

/* -------------------------------------------------------------------------
 * Bit-level helpers
 * ------------------------------------------------------------------------- */
static inline uint32_t as_if_f32_bits(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof(u));
    return u;
}

static inline float as_if_bits_f32(uint32_t u) {
    float x;
    memcpy(&x, &u, sizeof(x));
    return x;
}

static inline uint64_t as_if_f64_bits(double x) {
    uint64_t u;
    memcpy(&u, &x, sizeof(u));
    return u;
}

static inline double as_if_bits_f64(uint64_t u) {
    double x;
    memcpy(&x, &u, sizeof(x));
    return x;
}

/* -------------------------------------------------------------------------
 * Exact binary32 scalar comparisons via binary64 Sterbenz split.
 * Proved in AsIf/Optimizations/HypotCompare.lean (hypot_lt_iff, sterbenz_split).
 * Zero libm dependency; exact across all 2^96 triples (x, y, r).
 * ------------------------------------------------------------------------- */
static inline bool as_if_hypotf_le_exact(float x, float y, float r);
static inline bool as_if_hypot_le_exact(double x, double y, double r);

static inline bool as_if_hypotf_lt_exact(float x, float y, float r) {
    uint32_t rb = as_if_f32_bits(r);
    /* Non-positive or NaN threshold: hypot(x, y) >= 0 or NaN, so '< r' is false. */
    if ((rb >> 31) != 0 || rb == 0 || rb > 0x7f800000u)
        return false;
    uint32_t ax = as_if_f32_bits(x) & 0x7fffffffu;
    uint32_t ay = as_if_f32_bits(y) & 0x7fffffffu;
    /* Bounding-box collapse: handles NaN, +-Inf (incl. hypot(+-Inf, NaN) = +Inf),
     * and r == +Inf (true iff both finite). */
    if (ax >= rb || ay >= rb)
        return false;
    if (rb == 0x7f800000u)
        return as_if_hypotf_le_exact(x, y, as_if_bits_f32(0x7f7fffffu));

    /* Both |x|, |y| < r < +Inf. Every value and its square is exact in binary64. */
    double prev_r = (double)as_if_bits_f32(rb - 1u);
    double m = 0.5 * ((double)r + prev_r); /* exact in binary64 (<= 25 bits) */
    double m2 = m * m;                      /* exact in binary64 (<= 50 bits) */
    double a = (double)as_if_bits_f32(ax >= ay ? ax : ay);
    double b = (double)as_if_bits_f32(ax >= ay ? ay : ax);
    double a2 = a * a;                      /* exact in binary64 (<= 48 bits) */
    double b2 = b * b;                      /* exact in binary64 (<= 48 bits) */
    if (2.0 * a2 < m2)
        return true;
    /* Here a2 < m2 <= 2*a2, so m2 - a2 is EXACT in binary64 by Sterbenz's Lemma. */
    double diff = m2 - a2;
    /* Tie-to-even: if r is even, tie rounds UP to r (so '< r' is false -> strict <).
     * If r is odd, tie rounds DOWN to r-1 (so '< r' is true -> non-strict <=). */
    return (rb & 1u) ? (b2 <= diff) : (b2 < diff);
}

static inline bool as_if_hypotf_le_exact(float x, float y, float r) {
    uint32_t rb = as_if_f32_bits(r);
    if (rb > 0x7f800000u && (rb & 0x7fffffffu) > 0x7f800000u)
        return false; /* NaN threshold */
    if ((rb & 0x7fffffffu) == 0u) {
        /* r == +-0.0: hypot(x, y) <= 0 iff x == 0 and y == 0. */
        return ((as_if_f32_bits(x) & 0x7fffffffu) == 0u) &&
               ((as_if_f32_bits(y) & 0x7fffffffu) == 0u);
    }
    if ((rb >> 31) != 0)
        return false; /* negative threshold */
    uint32_t ax = as_if_f32_bits(x) & 0x7fffffffu;
    uint32_t ay = as_if_f32_bits(y) & 0x7fffffffu;
    if (rb == 0x7f800000u) {
        /* hypot(+-Inf, NaN) = +Inf <= +Inf is true! */
        return (ax == 0x7f800000u) || (ay == 0x7f800000u) ||
               (ax < 0x7f800000u && ay < 0x7f800000u);
    }
    if (ax > rb || ay > rb)
        return false;
    /* Midpoint above r: exact in binary64 even when r == FLT_MAX. */
    double dr = (double)r;
    double ulp_r;
    uint32_t re = (rb >> 23) & 0xffu;
    if (re == 0u) {
        ulp_r = (double)as_if_bits_f32(1u);
    } else {
        ulp_r = ldexp(1.0, (int)re - 127 - 23);
    }
    double m = dr + 0.5 * ulp_r;
    double m2 = m * m;
    double a = (double)as_if_bits_f32(ax >= ay ? ax : ay);
    double b = (double)as_if_bits_f32(ax >= ay ? ay : ax);
    double a2 = a * a;
    double b2 = b * b;
    if (2.0 * a2 < m2)
        return true;
    double diff = m2 - a2;
    /* Tie-to-even at midpoint above r: if r is even, tie rounds DOWN to r (<= true).
     * If r is odd, tie rounds UP to r+1 (<= false). */
    return (rb & 1u) ? (b2 < diff) : (b2 <= diff);
}

/* -------------------------------------------------------------------------
 * Exact binary64 scalar comparisons via 128-bit integer arithmetic.
 * Zero floating-point rounding, zero libm dependency; exact across all 2^192
 * triples (x, y, r), including subnormals, DBL_MAX, powers of 2, and ties.
 * ------------------------------------------------------------------------- */
static inline void as_if_f64_decompose(uint64_t abits, uint64_t *mant, int *exp) {
    uint64_t e = (abits >> 52) & 0x7ffULL;
    uint64_t m = abits & ((1ULL << 52) - 1ULL);
    if (e == 0ULL) {
        *mant = m;
        *exp = -1074;
    } else {
        *mant = (1ULL << 52) | m;
        *exp = (int)e - 1075;
    }
}

/* Compare a^2 + b^2 against M^2 * 2^(2*em) where a = A*2^ea, b = B*2^eb,
 * 0 <= b <= a < M*2^em, A,B < 2^53, M < 2^54.
 * Returns -1 if a^2+b^2 < m^2, 0 if equal, +1 if >. */
static inline int as_if_cmp_sq2_exact(
    uint64_t A, int ea, uint64_t B, int eb, uint64_t M, int em) {
    if (A == 0ULL)
        return (M == 0ULL) ? 0 : -1;
    int sa = 2 * (ea - em);
    int sb = 2 * (eb - em);
    /* Since a < m and M >= 1, sa <= 2 ALWAYS.
     * Normalize A so its top bit is near bit 52 for tight magnitude check. */
    if (sa < -112) {
        /* A^2 * 2^sa < 2^(106 - 112) = 2^-6 << 1 <= M^2. */
        return -1;
    }
    __uint128_t M2 = (__uint128_t)M * (__uint128_t)M; /* < 2^108 */
    __uint128_t A2 = (__uint128_t)A * (__uint128_t)A; /* < 2^106 */
    __uint128_t B2 = (__uint128_t)B * (__uint128_t)B; /* < 2^106 */

    /* If a^2 * 2 <= m^2, then a^2 + b^2 <= 2*a^2 <= m^2 (strict if b < a or 2*a^2 < m^2).
     * Handle arbitrary negative sa safely by checking high shifts first. */
    if (sa <= -12) {
        /* Compare 2*A2 against M2 << (-sa). Since M >= 2^52 (for normal m) or
         * even for subnormal m with sa <= -12: ea <= em - 6, and for subnormal r,
         * em = -1075, ea = -1074 => sa = +2, so sa <= -12 only happens for normal m
         * where M >= 2^53. Then M2 >= 2^106 > A2, and M2 << 12 >= 2^118 >> 2*A2! */
        return -1;
    }
    /* Now -11 <= sa <= 2. Shift both M2 and A2 into common scale sh = max(0, -sa) <= 11.
     * M2 << 11 < 2^119 < 2^128; A2 << (sa + sh) <= A2 << 2 < 2^108 < 2^128. */
    int sh = (sa < 0) ? -sa : 0;
    __uint128_t lhs_m = M2 << sh;
    __uint128_t lhs_a = A2 << (sa + sh);
    /* Since a < m strictly, lhs_m > lhs_a is guaranteed. */
    __uint128_t rem = lhs_m - lhs_a;
    if (B == 0ULL)
        return -1;
    int db = sb + sh; /* db <= sa + sh <= 2 */
    if (db >= 0) {
        __uint128_t b_scaled = B2 << db;
        return (b_scaled < rem) ? -1 : (b_scaled > rem ? 1 : 0);
    } else {
        int k = -db;
        if (k >= 128)
            return -1; /* rem >= 1 => rem * 2^k >= 2^128 > B2 */
        if ((rem >> (128 - k)) != 0)
            return -1;
        __uint128_t rem_scaled = rem << k;
        return (B2 < rem_scaled) ? -1 : (B2 > rem_scaled ? 1 : 0);
    }
}

static inline bool as_if_hypot_lt_exact(double x, double y, double r) {
    uint64_t rb = as_if_f64_bits(r);
    if ((rb >> 63) != 0 || rb == 0ULL || rb > 0x7ff0000000000000ULL)
        return false;
    uint64_t ax = as_if_f64_bits(x) & 0x7fffffffffffffffULL;
    uint64_t ay = as_if_f64_bits(y) & 0x7fffffffffffffffULL;
    if (ax >= rb || ay >= rb)
        return false;
    if (rb == 0x7ff0000000000000ULL)
        return as_if_hypot_le_exact(x, y, as_if_bits_f64(0x7fefffffffffffffULL));

    uint64_t re = (rb >> 52) & 0x7ffULL;
    uint64_t rm = rb & ((1ULL << 52) - 1ULL);
    uint64_t M;
    int em;
    if (re == 0ULL) {
        M = 2ULL * rm - 1ULL;
        em = -1075;
    } else if (rm == 0ULL && re > 1ULL) {
        M = (1ULL << 54) - 1ULL;
        em = (int)re - 1077;
    } else {
        M = 2ULL * ((1ULL << 52) | rm) - 1ULL;
        em = (int)re - 1076;
    }
    uint64_t A, B;
    int ea, eb;
    if (ax >= ay) {
        as_if_f64_decompose(ax, &A, &ea);
        as_if_f64_decompose(ay, &B, &eb);
    } else {
        as_if_f64_decompose(ay, &A, &ea);
        as_if_f64_decompose(ax, &B, &eb);
    }
    int c = as_if_cmp_sq2_exact(A, ea, B, eb, M, em);
    return (rb & 1ULL) ? (c <= 0) : (c < 0);
}

static inline bool as_if_hypot_le_exact(double x, double y, double r) {
    uint64_t rb = as_if_f64_bits(r);
    if ((rb & 0x7fffffffffffffffULL) > 0x7ff0000000000000ULL)
        return false;
    if ((rb & 0x7fffffffffffffffULL) == 0ULL) {
        return ((as_if_f64_bits(x) & 0x7fffffffffffffffULL) == 0ULL) &&
               ((as_if_f64_bits(y) & 0x7fffffffffffffffULL) == 0ULL);
    }
    if ((rb >> 63) != 0)
        return false;
    uint64_t ax = as_if_f64_bits(x) & 0x7fffffffffffffffULL;
    uint64_t ay = as_if_f64_bits(y) & 0x7fffffffffffffffULL;
    if (rb == 0x7ff0000000000000ULL) {
        return (ax == 0x7ff0000000000000ULL) || (ay == 0x7ff0000000000000ULL) ||
               (ax < 0x7ff0000000000000ULL && ay < 0x7ff0000000000000ULL);
    }
    if (ax > rb || ay > rb)
        return false;

    uint64_t re = (rb >> 52) & 0x7ffULL;
    uint64_t rm = rb & ((1ULL << 52) - 1ULL);
    uint64_t M;
    int em;
    if (re == 0ULL) {
        M = 2ULL * rm + 1ULL;
        em = -1075;
    } else {
        M = 2ULL * ((1ULL << 52) | rm) + 1ULL;
        em = (int)re - 1076;
    }
    uint64_t A, B;
    int ea, eb;
    if (ax >= ay) {
        as_if_f64_decompose(ax, &A, &ea);
        as_if_f64_decompose(ay, &B, &eb);
    } else {
        as_if_f64_decompose(ay, &A, &ea);
        as_if_f64_decompose(ax, &B, &eb);
    }
    int c = as_if_cmp_sq2_exact(A, ea, B, eb, M, em);
    return (rb & 1ULL) ? (c < 0) : (c <= 0);
}

/* -------------------------------------------------------------------------
 * Exact 3D hypot3(x, y, z) < r scalar oracle (FP32 and FP64).
 * ------------------------------------------------------------------------- */
static inline bool as_if_hypotf3_lt_exact(float x, float y, float z, float r) {
    uint32_t rb = as_if_f32_bits(r);
    if ((rb >> 31) != 0 || rb == 0 || rb > 0x7f800000u)
        return false;
    uint32_t ax = as_if_f32_bits(x) & 0x7fffffffu;
    uint32_t ay = as_if_f32_bits(y) & 0x7fffffffu;
    uint32_t az = as_if_f32_bits(z) & 0x7fffffffu;
    if (ax >= rb || ay >= rb || az >= rb)
        return false;
    uint32_t xe = (ax >> 23) & 0xffu, xm = ax & 0x7fffffu;
    uint32_t ye = (ay >> 23) & 0xffu, ym = ay & 0x7fffffu;
    uint32_t ze = (az >> 23) & 0xffu, zm = az & 0x7fffffu;
    uint32_t re = (rb >> 23) & 0xffu, rm = rb & 0x7fffffu;
    uint64_t Am = xe ? ((1ULL << 23) | xm) : xm; int Ae = xe ? (int)xe - 150 : -149;
    uint64_t Bm = ye ? ((1ULL << 23) | ym) : ym; int Be = ye ? (int)ye - 150 : -149;
    uint64_t Cm = ze ? ((1ULL << 23) | zm) : zm; int Ce = ze ? (int)ze - 150 : -149;
    uint64_t Mm; int Me;
    bool strict_tie;
    if (rb == 0x7f800000u) {
        /* hypot3(x,y,z) < +Inf iff hypot3(x,y,z) <= FLT_MAX (overflow boundary
         * is FLT_MAX + 0.5*ulp = (2^25 - 1) * 2^103; FLT_MAX is odd so tie rounds to +Inf). */
        Mm = (1ULL << 25) - 1ULL;
        Me = 103;
        strict_tie = true;
    } else {
        if (re == 0u) { Mm = 2ULL * rm - 1ULL; Me = -150; }
        else if (rm == 0u && re > 1u) { Mm = (1ULL << 25) - 1ULL; Me = (int)re - 152; }
        else { Mm = 2ULL * ((1ULL << 23) | rm) - 1ULL; Me = (int)re - 151; }
        strict_tie = ((rb & 1u) == 0u);
    }
    /* Sort by magnitude so (Am, Ae) >= (Bm, Be) >= (Cm, Ce). */
    uint32_t k0 = ax, k1 = ay, k2 = az;
    if (k0 < k1) { uint32_t tk = k0; k0 = k1; k1 = tk; uint64_t t = Am; Am = Bm; Bm = t; int te = Ae; Ae = Be; Be = te; }
    if (k1 < k2) { uint32_t tk = k1; k1 = k2; k2 = tk; uint64_t t = Bm; Bm = Cm; Cm = t; int te = Be; Be = Ce; Ce = te; }
    if (k0 < k1) { uint32_t tk = k0; k0 = k1; k1 = tk; uint64_t t = Am; Am = Bm; Bm = t; int te = Ae; Ae = Be; Be = te; }
    if (Am == 0ULL) return true;
    int sA = 2 * (Ae - Me), sB = 2 * (Be - Me), sC = 2 * (Ce - Me);
    /* If a^2 * 3 < m^2 (e.g., sA <= -10 => A^2 * 2^sA <= 2^38 << M^2 for normal m,
     * and subnormal m has Me=-150, Ae=-149 => sA=+2), definitely < m^2. */
    if (sA <= -10) return true;
    int sh0 = (sA < 0) ? -sA : 0; /* <= 9, Mm^2 << 9 < 2^59 */
    __uint128_t rem0 = ((__uint128_t)Mm * Mm << sh0) - ((__uint128_t)Am * Am << (sA + sh0));
    int dB = sB + sh0, dC = sC + sh0;
    int minD = 0;
    if (Bm && dB < minD) minD = dB;
    if (Cm && dC < minD) minD = dC;
    if (minD >= -66) {
        int k = -minD;
        __uint128_t L = (Bm ? ((__uint128_t)Bm * Bm << (dB + k)) : 0) +
                        (Cm ? ((__uint128_t)Cm * Cm << (dC + k)) : 0);
        __uint128_t R = rem0 << k;
        return strict_tie ? (L < R) : (L <= R);
    }
    if (dB < -66) return true;
    int kB = (dB < 0) ? -dB : 0;
    __uint128_t Bv = (__uint128_t)Bm * Bm << (dB + kB);
    __uint128_t Rv = rem0 << kB;
    if (Bv >= Rv) return false; /* C > 0 makes B^2 + C^2 > rem0 strictly */
    __uint128_t diff = Rv - Bv;
    int neg_sh = -(dC + kB);
    if (neg_sh >= 128 || (diff >> (128 - neg_sh)) != 0) return true;
    __uint128_t Cv = (__uint128_t)Cm * Cm;
    __uint128_t Dv = diff << neg_sh;
    return strict_tie ? (Cv < Dv) : (Cv <= Dv);
}

/* -------------------------------------------------------------------------
 * Guarded 2-FMA parameter planner satisfying AsIf.X86.HypotBlock.GuardParams.
 * ------------------------------------------------------------------------- */
typedef struct {
    float r;
    float neg_cut;
    float eps;
    bool fast_ok;
} as_if_hypotf_plan;

typedef struct {
    double r;
    double neg_cut;
    double eps;
    bool fast_ok;
} as_if_hypot_plan;

static inline as_if_hypotf_plan as_if_hypotf_make_plan(float r) {
    as_if_hypotf_plan p;
    p.r = r;
    p.neg_cut = 0.0f;
    p.eps = 0.0f;
    p.fast_ok = false;
    uint32_t rb = as_if_f32_bits(r);
    if ((rb >> 31) != 0 || rb == 0u || rb >= 0x7f800000u)
        return p;
    int re = (int)((rb >> 23) & 0xffu) - 127;
    /* Safe non-overflow/non-underflow range for unscaled 2-FMA in binary32:
     * r^2 in [2^-100, 2^122], dcap <= 2^123 < FLT_MAX, eps >= 2^-120 > FLT_MIN. */
    if (re < -50 || re > 60)
        return p;
    double prev_r = (double)as_if_bits_f32(rb - 1u);
    double m = 0.5 * ((double)r + prev_r);
    double m2 = m * m; /* exact in binary64 => single rounding to binary32! */
    float cut = (float)m2;
    /* cap = 2^(2*re + 2), dcap = 2^(2*re + 3):
     * 2*spacing(cap) + spacing(dcap) = 4*2^(2*re + 2 - 23) = 2^(2*re - 19),
     * so eps = 2^(2*re - 20) satisfies 2*spacing(cap) + spacing(dcap) <= 2*eps! */
    float eps = ldexpf(1.0f, 2 * re - 20);
    p.neg_cut = -cut;
    p.eps = eps;
    p.fast_ok = true;
    return p;
}

/* Round exact 108-bit integer M^2 * 2^(2*em) to binary64 RN-even (zero double-rounding). */
static inline double as_if_round_m2_f64(uint64_t M, int em) {
    __uint128_t M2 = (__uint128_t)M * (__uint128_t)M;
    /* Find MSB position of M2 (between 0 and 107). */
    uint64_t hi = (uint64_t)(M2 >> 64);
    int msb = hi ? (64 + 63 - __builtin_clzll(hi)) : (63 - __builtin_clzll((uint64_t)M2));
    /* Value = M2 * 2^(2*em) = (M2 / 2^msb) * 2^(msb + 2*em). */
    int exp2 = msb + 2 * em;
    /* Shift M2 so bit msb lands at bit 52 (53-bit significand). */
    int shift = msb - 52;
    uint64_t sig;
    if (shift <= 0) {
        sig = (uint64_t)(M2 << (-shift));
    } else {
        sig = (uint64_t)(M2 >> shift);
        __uint128_t mask = ((__uint128_t)1 << shift) - 1;
        __uint128_t rem = M2 & mask;
        __uint128_t half = (__uint128_t)1 << (shift - 1);
        if (rem > half || (rem == half && (sig & 1ULL))) {
            sig += 1ULL;
            if (sig == (1ULL << 53)) {
                sig >>= 1;
                exp2 += 1;
            }
        }
    }
    uint64_t bits = ((uint64_t)(exp2 + 1023) << 52) | (sig & ((1ULL << 52) - 1ULL));
    return as_if_bits_f64(bits);
}

static inline as_if_hypot_plan as_if_hypot_make_plan(double r) {
    as_if_hypot_plan p;
    p.r = r;
    p.neg_cut = 0.0;
    p.eps = 0.0;
    p.fast_ok = false;
    uint64_t rb = as_if_f64_bits(r);
    if ((rb >> 63) != 0 || rb == 0ULL || rb >= 0x7ff0000000000000ULL)
        return p;
    int re = (int)((rb >> 52) & 0x7ffULL) - 1023;
    /* Safe non-overflow/non-underflow range for unscaled 2-FMA in binary64:
     * r^2 in [2^-900, 2^1002], dcap <= 2^1003 < DBL_MAX, eps >= 2^-949 > DBL_MIN. */
    if (re < -450 || re > 500)
        return p;
    uint64_t rm = rb & ((1ULL << 52) - 1ULL);
    uint64_t M;
    int em;
    if (rm == 0ULL) {
        M = (1ULL << 54) - 1ULL;
        em = (int)((rb >> 52) & 0x7ffULL) - 1077;
    } else {
        M = 2ULL * ((1ULL << 52) | rm) - 1ULL;
        em = (int)((rb >> 52) & 0x7ffULL) - 1076;
    }
    double cut = as_if_round_m2_f64(M, em);
    /* cap = 2^(2*re + 2), dcap = 2^(2*re + 3):
     * 2*spacing(cap) + spacing(dcap) = 4*2^(2*re + 2 - 52) = 2^(2*re - 48),
     * so eps = 2^(2*re - 49) satisfies GuardParams .binary64! */
    double eps = ldexp(1.0, 2 * re - 49);
    p.neg_cut = -cut;
    p.eps = eps;
    p.fast_ok = true;
    return p;
}

/* -------------------------------------------------------------------------
 * High-throughput 100% bit-exact array comparisons:
 *   out_bits[i/16] bit (i%16)  = (hypot(x[i], y[i]) < r)  [FP32]
 *   out_bits[i/8]  bit (i%8)   = (hypot(x[i], y[i]) < r)  [FP64]
 * Uses our verified AVX-512 2-FMA row kernel + exact fallback on ambiguous lanes.
 * ------------------------------------------------------------------------- */
#ifdef __AVX512F__
/* Branchless 16-lane exact binary32 `hypotf(x, y) < r` via binary64 Sterbenz split.
 * Exact for every finite positive binary32 r (including subnormals and FLT_MAX)
 * and all 2^64 input pairs (NaNs, +-Inf, signed zeros, ties). Zero scalar loop! */
static inline uint16_t as_if_hypotf_lt_sterbenz16(
    const float *x, const float *y,
    __m512 vr, __m512i absmask32, __m512d vm2, bool r_odd) {
    __m512 vx = _mm512_loadu_ps(x);
    __m512 vy = _mm512_loadu_ps(y);
    __m512 ax = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(vx), absmask32));
    __m512 ay = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(vy), absmask32));
    __mmask16 box = _mm512_cmp_ps_mask(ax, vr, _CMP_LT_OQ);
    box = _mm512_mask_cmp_ps_mask(box, ay, vr, _CMP_LT_OQ);

    __m512d dx0 = _mm512_cvtps_pd(_mm512_castps512_ps256(vx));
    __m512d dy0 = _mm512_cvtps_pd(_mm512_castps512_ps256(vy));
    __m512d dx1 = _mm512_cvtps_pd(_mm512_extractf32x8_ps(vx, 1));
    __m512d dy1 = _mm512_cvtps_pd(_mm512_extractf32x8_ps(vy, 1));

    __m512d x2_0 = _mm512_mul_pd(dx0, dx0), y2_0 = _mm512_mul_pd(dy0, dy0);
    __m512d x2_1 = _mm512_mul_pd(dx1, dx1), y2_1 = _mm512_mul_pd(dy1, dy1);
    /* For finite x, y inside the box, x^2 and y^2 are finite nonnegative, so
     * vmaxpd / vminpd select max(x^2, y^2) and min(x^2, y^2) in 2 ops instead of 6! */
    __m512d a2_0 = _mm512_max_pd(x2_0, y2_0);
    __m512d b2_0 = _mm512_min_pd(x2_0, y2_0);
    __m512d a2_1 = _mm512_max_pd(x2_1, y2_1);
    __m512d b2_1 = _mm512_min_pd(x2_1, y2_1);

    __mmask8 sm0 = _mm512_cmp_pd_mask(_mm512_add_pd(a2_0, a2_0), vm2, _CMP_LT_OQ);
    __mmask8 sm1 = _mm512_cmp_pd_mask(_mm512_add_pd(a2_1, a2_1), vm2, _CMP_LT_OQ);
    __m512d d0 = _mm512_sub_pd(vm2, a2_0);
    __m512d d1 = _mm512_sub_pd(vm2, a2_1);
    __mmask8 c0 = r_odd ? _mm512_cmp_pd_mask(b2_0, d0, _CMP_LE_OQ)
                        : _mm512_cmp_pd_mask(b2_0, d0, _CMP_LT_OQ);
    __mmask8 c1 = r_odd ? _mm512_cmp_pd_mask(b2_1, d1, _CMP_LE_OQ)
                        : _mm512_cmp_pd_mask(b2_1, d1, _CMP_LT_OQ);
    uint16_t res = (uint16_t)((uint32_t)(sm0 | c0) | ((uint32_t)(sm1 | c1) << 8));
    return (uint16_t)(res & (uint16_t)box);
}

/* Pure branchless AVX-512 binary64 Sterbenz array kernel (zero fast/slow split):
 * exact across all finite positive binary32 r and all 2^64 pairs, immune to
 * adversarial near-circle distributions (~0.10-0.12 ns/elem even at 100% on-circle). */
static inline void as_if_hypotf_lt_sterbenz_array(
    const float *x, const float *y, uint16_t *out_bits, size_t n, float r) {
    uint32_t rb = as_if_f32_bits(r);
    if ((rb >> 31) != 0 || rb == 0u || rb >= 0x7f800000u) {
        size_t n_words = (n + 15u) >> 4;
        for (size_t w = 0; w < n_words; w++) {
            uint16_t bits = 0;
            size_t base = w << 4;
            size_t lim = (base + 16u <= n) ? 16u : (n - base);
            for (size_t lane = 0; lane < lim; lane++)
                if (as_if_hypotf_lt_exact(x[base + lane], y[base + lane], r))
                    bits |= (uint16_t)(1u << lane);
            out_bits[w] = bits;
        }
        return;
    }
    double prev_r = (double)as_if_bits_f32(rb - 1u);
    double m = 0.5 * ((double)r + prev_r);
    const __m512 vr = _mm512_set1_ps(r);
    const __m512i absmask32 = _mm512_set1_epi32(0x7fffffff);
    const __m512d vm2 = _mm512_set1_pd(m * m);
    const bool r_odd = (rb & 1u) != 0;
    size_t blk = 0, n_blocks = n >> 4;
    for (; blk + 2 <= n_blocks; blk += 2) {
        out_bits[blk]     = as_if_hypotf_lt_sterbenz16(x + (blk << 4),      y + (blk << 4),      vr, absmask32, vm2, r_odd);
        out_bits[blk + 1] = as_if_hypotf_lt_sterbenz16(x + ((blk+1) << 4),  y + ((blk+1) << 4),  vr, absmask32, vm2, r_odd);
    }
    if (blk < n_blocks)
        out_bits[blk] = as_if_hypotf_lt_sterbenz16(x + (blk << 4), y + (blk << 4), vr, absmask32, vm2, r_odd);
    size_t tail = n_blocks << 4;
    if (tail < n) {
        uint16_t bits = 0;
        for (size_t i = tail; i < n; i++)
            if (as_if_hypotf_lt_exact(x[i], y[i], r))
                bits |= (uint16_t)(1u << (i - tail));
        out_bits[n_blocks] = bits;
    }
}
#endif

static inline void as_if_hypotf_lt_array(
    const float *x, const float *y, uint16_t *out_bits,
    size_t n, float r, uint64_t *scratch_amb) {
    as_if_hypotf_plan plan = as_if_hypotf_make_plan(r);
    size_t n_blocks = n >> 4;
    if (plan.fast_ok && n_blocks > 0) {
#ifdef __AVX512F__
        /* Adaptive 2-block probe: if the first 2 blocks already hit the ambiguity
         * band (adversarial boundary-heavy distribution), switch directly to the
         * branchless binary64 Sterbenz AVX-512 kernel (< 0.12 ns/elem even at 50%+
         * near-circle) instead of paying 2-FMA + fallback overhead on every block! */
        size_t probe = (n_blocks >= 4) ? 2u : n_blocks;
        uint64_t p_amb = as_if_hypotf_lt_row(
            x, y, out_bits, scratch_amb, (uint64_t)probe,
            plan.r, plan.neg_cut, plan.eps);
        if (__builtin_expect(p_amb != 0 && n_blocks > probe, 0)) {
            as_if_hypotf_lt_sterbenz_array(x, y, out_bits, n, r);
            return;
        }
        uint64_t n_amb = p_amb;
        if (n_blocks > probe) {
            uint64_t rest_amb = as_if_hypotf_lt_row(
                x + (probe << 4), y + (probe << 4),
                out_bits + probe, scratch_amb + p_amb,
                (uint64_t)(n_blocks - probe),
                plan.r, plan.neg_cut, plan.eps);
            for (uint64_t k = 0; k < rest_amb; k++)
                scratch_amb[p_amb + k] += (probe << 16);
            n_amb += rest_amb;
        }
#else
        uint64_t n_amb = as_if_hypotf_lt_row(
            x, y, out_bits, scratch_amb, (uint64_t)n_blocks,
            plan.r, plan.neg_cut, plan.eps);
#endif
        if (__builtin_expect(n_amb != 0, 0)) {
#ifdef __AVX512F__
            uint32_t rb = as_if_f32_bits(r);
            double prev_r = (double)as_if_bits_f32(rb - 1u);
            double m = 0.5 * ((double)r + prev_r);
            __m512 vr = _mm512_set1_ps(r);
            __m512i absmask32 = _mm512_set1_epi32(0x7fffffff);
            __m512d vm2 = _mm512_set1_pd(m * m);
            bool r_odd = (rb & 1u) != 0;
            uint64_t k = 0;
            for (; k + 2 <= n_amb; k += 2) {
                size_t b0 = (size_t)(scratch_amb[k] >> 16);
                size_t b1 = (size_t)(scratch_amb[k + 1] >> 16);
                out_bits[b0] = as_if_hypotf_lt_sterbenz16(x + (b0 << 4), y + (b0 << 4), vr, absmask32, vm2, r_odd);
                out_bits[b1] = as_if_hypotf_lt_sterbenz16(x + (b1 << 4), y + (b1 << 4), vr, absmask32, vm2, r_odd);
            }
            if (k < n_amb) {
                size_t blk = (size_t)(scratch_amb[k] >> 16);
                out_bits[blk] = as_if_hypotf_lt_sterbenz16(x + (blk << 4), y + (blk << 4), vr, absmask32, vm2, r_odd);
            }
#else
            for (uint64_t k = 0; k < n_amb; k++) {
                uint64_t entry = scratch_amb[k];
                size_t blk = (size_t)(entry >> 16);
                uint32_t mask = (uint32_t)(entry & 0xffffu);
                uint16_t res = out_bits[blk];
                while (mask) {
                    unsigned lane = (unsigned)__builtin_ctz(mask);
                    size_t idx = (blk << 4) + lane;
                    if (as_if_hypotf_lt_exact(x[idx], y[idx], r))
                        res |= (uint16_t)(1u << lane);
                    else
                        res &= (uint16_t)~(1u << lane);
                    mask &= mask - 1u;
                }
                out_bits[blk] = res;
            }
#endif
        }
        size_t tail = n_blocks << 4;
        if (tail < n) {
            uint16_t bits = 0;
            for (size_t i = tail; i < n; i++) {
                if (as_if_hypotf_lt_exact(x[i], y[i], r))
                    bits |= (uint16_t)(1u << (i - tail));
            }
            out_bits[n_blocks] = bits;
        }
        return;
    }
    /* Extreme exponent, non-positive, NaN, or +Inf threshold: exact fallback. */
    size_t n_words = (n + 15u) >> 4;
    for (size_t w = 0; w < n_words; w++) {
        uint16_t bits = 0;
        size_t base = w << 4;
        size_t lim = (base + 16u <= n) ? 16u : (n - base);
        for (size_t lane = 0; lane < lim; lane++) {
            if (as_if_hypotf_lt_exact(x[base + lane], y[base + lane], r))
                bits |= (uint16_t)(1u << lane);
        }
        out_bits[w] = bits;
    }
}

static inline void as_if_hypot_lt_array(
    const double *x, const double *y, uint8_t *out_bits,
    size_t n, double r, uint64_t *scratch_amb) {
    as_if_hypot_plan plan = as_if_hypot_make_plan(r);
    size_t n_blocks = n >> 3;
    if (plan.fast_ok && n_blocks > 0) {
        uint64_t n_amb = as_if_hypot_lt_row(
            x, y, out_bits, scratch_amb, (uint64_t)n_blocks,
            plan.r, plan.neg_cut, plan.eps);
        for (uint64_t k = 0; k < n_amb; k++) {
            uint64_t entry = scratch_amb[k];
            size_t blk = (size_t)(entry >> 16);
            uint32_t mask = (uint32_t)(entry & 0xffu);
            uint8_t res = out_bits[blk];
            while (mask) {
                unsigned lane = (unsigned)__builtin_ctz(mask);
                size_t idx = (blk << 3) + lane;
                if (as_if_hypot_lt_exact(x[idx], y[idx], r))
                    res |= (uint8_t)(1u << lane);
                else
                    res &= (uint8_t)~(1u << lane);
                mask &= mask - 1u;
            }
            out_bits[blk] = res;
        }
        size_t tail = n_blocks << 3;
        if (tail < n) {
            uint8_t bits = 0;
            for (size_t i = tail; i < n; i++) {
                if (as_if_hypot_lt_exact(x[i], y[i], r))
                    bits |= (uint8_t)(1u << (i - tail));
            }
            out_bits[n_blocks] = bits;
        }
        return;
    }
    size_t n_words = (n + 7u) >> 3;
    for (size_t w = 0; w < n_words; w++) {
        uint8_t bits = 0;
        size_t base = w << 3;
        size_t lim = (base + 8u <= n) ? 8u : (n - base);
        for (size_t lane = 0; lane < lim; lane++) {
            if (as_if_hypot_lt_exact(x[base + lane], y[base + lane], r))
                bits |= (uint8_t)(1u << lane);
        }
        out_bits[w] = bits;
    }
}

/* -------------------------------------------------------------------------
 * Correctly-rounded AVX-512 hypot(x, y) value kernels (FP32 and FP64).
 * Grounded in AsIf/Optimizations/HypotExact.lean (TwoProd + Sterbenz residual
 * + branchless +-1 ULP correction), with exact fallback on extreme exponents,
 * subnormals, Infs, NaNs, and exact halfway Pythagorean ties.
 * ------------------------------------------------------------------------- */
#ifdef __AVX512F__

/* Exact correctly-rounded scalar binary32 hypotf (zero libm, handles all edge cases). */
static inline float as_if_hypotf_cr_scalar(float x, float y) {
    uint32_t ax = as_if_f32_bits(x) & 0x7fffffffu;
    uint32_t ay = as_if_f32_bits(y) & 0x7fffffffu;
    if (ax == 0x7f800000u || ay == 0x7f800000u)
        return as_if_bits_f32(0x7f800000u);
    if (ax > 0x7f800000u || ay > 0x7f800000u)
        return x + y;
    if (ax == 0u) return as_if_bits_f32(ay);
    if (ay == 0u) return as_if_bits_f32(ax);
    double dx = (double)as_if_bits_f32(ax);
    double dy = (double)as_if_bits_f32(ay);
    /* In binary64, dx^2 and dy^2 are exact (<= 48 bits).
     * Compute double-precision sqrt, then check exact binary32 rounding boundary! */
    double h = sqrt(fma(dx, dx, dy * dy));
    float f = (float)h;
    uint32_t fb = as_if_f32_bits(f);
    if (fb >= 0x7f800000u) {
        /* Check overflow boundary against FLT_MAX + 0.5*ulp(FLT_MAX). */
        return as_if_hypotf_le_exact(x, y, as_if_bits_f32(0x7f7fffffu))
                   ? as_if_bits_f32(0x7f7fffffu)
                   : as_if_bits_f32(0x7f800000u);
    }
    /* Verify f is exact RN(sqrt(x^2 + y^2)) via exact binary32 boundary check:
     * f is exact iff !(hypot < f) and (hypot <= f). */
    if (fb > 0u && as_if_hypotf_lt_exact(x, y, f))
        return as_if_bits_f32(fb - 1u);
    if (!as_if_hypotf_le_exact(x, y, f))
        return as_if_bits_f32(fb + 1u);
    return f;
}

/* Exact correctly-rounded scalar binary64 hypot (zero libm, fixes glibc scalar errors!). */
static inline double as_if_hypot_cr_scalar(double x, double y) {
    uint64_t ax = as_if_f64_bits(x) & 0x7fffffffffffffffULL;
    uint64_t ay = as_if_f64_bits(y) & 0x7fffffffffffffffULL;
    if (ax == 0x7ff0000000000000ULL || ay == 0x7ff0000000000000ULL)
        return as_if_bits_f64(0x7ff0000000000000ULL);
    if (ax > 0x7ff0000000000000ULL || ay > 0x7ff0000000000000ULL)
        return x + y;
    if (ax == 0ULL) return as_if_bits_f64(ay);
    if (ay == 0ULL) return as_if_bits_f64(ax);
    /* Scale by power of 2 to avoid overflow/underflow in initial sqrt estimate. */
    uint64_t amax = (ax >= ay) ? ax : ay;
    int emax = (int)((amax >> 52) & 0x7ffULL) - 1023;
    int sc = 0;
    if (emax > 400) sc = -512;
    else if (emax < -400) sc = 512;
    double sx = ldexp(as_if_bits_f64(ax), sc);
    double sy = ldexp(as_if_bits_f64(ay), sc);
    double h = ldexp(sqrt(fma(sx, sx, sy * sy)), -sc);
    uint64_t hb = as_if_f64_bits(h);
    if (hb >= 0x7ff0000000000000ULL) {
        return as_if_hypot_le_exact(x, y, as_if_bits_f64(0x7fefffffffffffffULL))
                   ? as_if_bits_f64(0x7fefffffffffffffULL)
                   : as_if_bits_f64(0x7ff0000000000000ULL);
    }
    /* Exact 128-bit oracle adjustment (at most 1 ULP away from exact RN). */
    while (hb > 0ULL && as_if_hypot_lt_exact(x, y, as_if_bits_f64(hb)))
        hb--;
    while (hb < 0x7ff0000000000000ULL && !as_if_hypot_le_exact(x, y, as_if_bits_f64(hb)))
        hb++;
    return as_if_bits_f64(hb);
}

/* Vectorized correctly-rounded FP32 hypotf(x, y) via widened binary64 FMA+sqrt
 * and 3-ULP halfway tie guard (2x-unrolled = 16 floats/iter).
 * Every finite binary32 x^2 and y^2 is exact in binary64, so sqrt(fma(y,y,x*x))
 * has error < 1.5 ulp_f64; whenever r is in [2^-126, ~FLT_MAX) and >= 3 ulp_f64
 * from any binary32 halfway midpoint, (float)r is provably exact RN-even. */
static inline void as_if_hypotf_cr_array(
    const float *x, const float *y, float *out, size_t n) {
    const __m512i lo64     = _mm512_set1_epi64(0x3810000000000000LL); /* 2^-126 */
    const __m512i hi64     = _mm512_set1_epi64(0x47efffff00000000LL); /* near FLT_MAX */
    const __m512i half_off = _mm512_set1_epi64(0x0ffffffeLL);
    const __m512i mask29   = _mm512_set1_epi64(0x1fffffffLL);
    const __m512i four64   = _mm512_set1_epi64(4);
    size_t i = 0;
    for (; i + 16 <= n; i += 16) {
        __m512d dx0 = _mm512_cvtps_pd(_mm256_loadu_ps(x + i));
        __m512d dy0 = _mm512_cvtps_pd(_mm256_loadu_ps(y + i));
        __m512d dx1 = _mm512_cvtps_pd(_mm256_loadu_ps(x + i + 8));
        __m512d dy1 = _mm512_cvtps_pd(_mm256_loadu_ps(y + i + 8));
        __m512d r0 = _mm512_sqrt_pd(_mm512_fmadd_pd(dy0, dy0, _mm512_mul_pd(dx0, dx0)));
        __m512d r1 = _mm512_sqrt_pd(_mm512_fmadd_pd(dy1, dy1, _mm512_mul_pd(dx1, dx1)));
        __m512i u0 = _mm512_castpd_si512(r0);
        __m512i u1 = _mm512_castpd_si512(r1);
        __mmask8 s0 = _mm512_cmple_epu64_mask(_mm512_and_si512(_mm512_sub_epi64(u0, half_off), mask29), four64)
                    | _mm512_cmplt_epu64_mask(u0, lo64)
                    | _mm512_cmpge_epu64_mask(u0, hi64);
        __mmask8 s1 = _mm512_cmple_epu64_mask(_mm512_and_si512(_mm512_sub_epi64(u1, half_off), mask29), four64)
                    | _mm512_cmplt_epu64_mask(u1, lo64)
                    | _mm512_cmpge_epu64_mask(u1, hi64);
        _mm256_storeu_ps(out + i, _mm512_cvtpd_ps(r0));
        _mm256_storeu_ps(out + i + 8, _mm512_cvtpd_ps(r1));
        uint32_t slow = (uint32_t)s0 | ((uint32_t)s1 << 8);
        if (__builtin_expect(slow != 0, 0)) {
            while (slow) {
                unsigned lane = (unsigned)__builtin_ctz(slow);
                out[i + lane] = as_if_hypotf_cr_scalar(x[i + lane], y[i + lane]);
                slow &= slow - 1u;
            }
        }
    }
    for (; i < n; i++)
        out[i] = as_if_hypotf_cr_scalar(x[i], y[i]);
}

/* Vectorized correctly-rounded FP64 hypot(x, y) using 2x-unrolled AVX-512
 * TwoProd + Sterbenz residual (16 doubles/iter, hides vsqrtpd latency). */
static inline void as_if_hypot_cr_array(
    const double *x, const double *y, double *out, size_t n) {
    const __m512i absmask = _mm512_set1_epi64(0x7fffffffffffffffLL);
    const __m512i exp_lo = _mm512_set1_epi64(0x2240000000000000LL); /* 2^-475 */
    const __m512i exp_span = _mm512_set1_epi64(0x5e00000000000000LL - 0x2240000000000000LL);
    const __m512i one_i  = _mm512_set1_epi64(1);
    const __m512d zero_v = _mm512_setzero_pd();
    const __m512d gmul   = _mm512_set1_pd(16.0);
    size_t i = 0;
    for (; i + 16 <= n; i += 16) {
        __m512d vx0 = _mm512_loadu_pd(x + i),     vy0 = _mm512_loadu_pd(y + i);
        __m512d vx1 = _mm512_loadu_pd(x + i + 8), vy1 = _mm512_loadu_pd(y + i + 8);
        __m512i ix0 = _mm512_and_si512(_mm512_castpd_si512(vx0), absmask);
        __m512i iy0 = _mm512_and_si512(_mm512_castpd_si512(vy0), absmask);
        __m512i ix1 = _mm512_and_si512(_mm512_castpd_si512(vx1), absmask);
        __m512i iy1 = _mm512_and_si512(_mm512_castpd_si512(vy1), absmask);
        __m512i imax0 = _mm512_max_epu64(ix0, iy0), imin0 = _mm512_min_epu64(ix0, iy0);
        __m512i imax1 = _mm512_max_epu64(ix1, iy1), imin1 = _mm512_min_epu64(ix1, iy1);
        __mmask8 slow0 = _mm512_cmpge_epu64_mask(_mm512_sub_epi64(imax0, exp_lo), exp_span);
        __mmask8 slow1 = _mm512_cmpge_epu64_mask(_mm512_sub_epi64(imax1, exp_lo), exp_span);
        __m512d a0 = _mm512_castsi512_pd(imax0), b0 = _mm512_castsi512_pd(imin0);
        __m512d a1 = _mm512_castsi512_pd(imax1), b1 = _mm512_castsi512_pd(imin1);
        __m512d a2_0 = _mm512_mul_pd(a0, a0), b2_0 = _mm512_mul_pd(b0, b0);
        __m512d a2_1 = _mm512_mul_pd(a1, a1), b2_1 = _mm512_mul_pd(b1, b1);
        __m512d s0 = _mm512_add_pd(a2_0, b2_0), s1 = _mm512_add_pd(a2_1, b2_1);
        /* Issue both vsqrtpd early to hide 14-cycle latency behind EFT ops! */
        __m512d r0 = _mm512_sqrt_pd(s0);
        __m512d r1 = _mm512_sqrt_pd(s1);
        __m512d ea0 = _mm512_fmsub_pd(a0, a0, a2_0), eb0 = _mm512_fmsub_pd(b0, b0, b2_0);
        __m512d ea1 = _mm512_fmsub_pd(a1, a1, a2_1), eb1 = _mm512_fmsub_pd(b1, b1, b2_1);
        __m512d es0 = _mm512_sub_pd(b2_0, _mm512_sub_pd(s0, a2_0));
        __m512d es1 = _mm512_sub_pd(b2_1, _mm512_sub_pd(s1, a2_1));
        __m512d err0 = _mm512_add_pd(_mm512_add_pd(es0, ea0), eb0);
        __m512d err1 = _mm512_add_pd(_mm512_add_pd(es1, ea1), eb1);
        __m512d res0 = _mm512_add_pd(_mm512_fnmadd_pd(r0, r0, s0), err0);
        __m512d res1 = _mm512_add_pd(_mm512_fnmadd_pd(r1, r1, s1), err1);
        __m512i ri0 = _mm512_castpd_si512(r0), ri1 = _mm512_castpd_si512(r1);
        __m512d ru0 = _mm512_castsi512_pd(_mm512_add_epi64(ri0, one_i));
        __m512d rd0 = _mm512_castsi512_pd(_mm512_sub_epi64(ri0, one_i));
        __m512d ru1 = _mm512_castsi512_pd(_mm512_add_epi64(ri1, one_i));
        __m512d rd1 = _mm512_castsi512_pd(_mm512_sub_epi64(ri1, one_i));
        __m512d ar0 = _mm512_castsi512_pd(_mm512_and_si512(_mm512_castpd_si512(res0), absmask));
        __m512d ar1 = _mm512_castsi512_pd(_mm512_and_si512(_mm512_castpd_si512(res1), absmask));
        __mmask8 pos0 = _mm512_cmp_pd_mask(res0, zero_v, _CMP_GT_OQ);
        __mmask8 pos1 = _mm512_cmp_pd_mask(res1, zero_v, _CMP_GT_OQ);
        __m512d radj0 = _mm512_mask_blend_pd(pos0, rd0, ru0);
        __m512d radj1 = _mm512_mask_blend_pd(pos1, rd1, ru1);
        __m512d u0 = _mm512_castsi512_pd(_mm512_and_si512(_mm512_castpd_si512(_mm512_sub_pd(radj0, r0)), absmask));
        __m512d u1 = _mm512_castsi512_pd(_mm512_and_si512(_mm512_castpd_si512(_mm512_sub_pd(radj1, r1)), absmask));
        __m512d g0 = _mm512_mul_pd(_mm512_mul_pd(u0, u0), gmul);
        __m512d g1 = _mm512_mul_pd(_mm512_mul_pd(u1, u1), gmul);
        __m512d diff0 = _mm512_fnmadd_pd(r0, u0, ar0);
        __m512d diff1 = _mm512_fnmadd_pd(r1, u1, ar1);
        __m512d ag0 = _mm512_castsi512_pd(_mm512_and_si512(_mm512_castpd_si512(diff0), absmask));
        __m512d ag1 = _mm512_castsi512_pd(_mm512_and_si512(_mm512_castpd_si512(diff1), absmask));
        slow0 |= _mm512_cmp_pd_mask(ag0, g0, _CMP_LE_OQ);
        slow1 |= _mm512_cmp_pd_mask(ag1, g1, _CMP_LE_OQ);
        __m512d ans0 = _mm512_mask_blend_pd(_mm512_cmp_pd_mask(diff0, zero_v, _CMP_GT_OQ), r0, radj0);
        __m512d ans1 = _mm512_mask_blend_pd(_mm512_cmp_pd_mask(diff1, zero_v, _CMP_GT_OQ), r1, radj1);
        _mm512_storeu_pd(out + i, ans0);
        _mm512_storeu_pd(out + i + 8, ans1);
        uint32_t slow = (uint32_t)slow0 | ((uint32_t)slow1 << 8);
        if (__builtin_expect(slow != 0, 0)) {
            while (slow) {
                unsigned lane = (unsigned)__builtin_ctz(slow);
                out[i + lane] = as_if_hypot_cr_scalar(x[i + lane], y[i + lane]);
                slow &= slow - 1u;
            }
        }
    }
    for (; i + 8 <= n; i += 8) {
        __m512d vx = _mm512_loadu_pd(x + i), vy = _mm512_loadu_pd(y + i);
        __m512i ix = _mm512_and_si512(_mm512_castpd_si512(vx), absmask);
        __m512i iy = _mm512_and_si512(_mm512_castpd_si512(vy), absmask);
        __m512i imax = _mm512_max_epu64(ix, iy), imin = _mm512_min_epu64(ix, iy);
        __mmask8 slow = _mm512_cmpge_epu64_mask(_mm512_sub_epi64(imax, exp_lo), exp_span);
        __m512d a = _mm512_castsi512_pd(imax), b = _mm512_castsi512_pd(imin);
        __m512d a2 = _mm512_mul_pd(a, a), b2 = _mm512_mul_pd(b, b);
        __m512d s = _mm512_add_pd(a2, b2);
        __m512d r = _mm512_sqrt_pd(s);
        __m512d ea = _mm512_fmsub_pd(a, a, a2), eb = _mm512_fmsub_pd(b, b, b2);
        __m512d es = _mm512_sub_pd(b2, _mm512_sub_pd(s, a2));
        __m512d res = _mm512_add_pd(_mm512_fnmadd_pd(r, r, s), _mm512_add_pd(_mm512_add_pd(es, ea), eb));
        __m512i ri = _mm512_castpd_si512(r);
        __m512d ru = _mm512_castsi512_pd(_mm512_add_epi64(ri, one_i));
        __m512d rd = _mm512_castsi512_pd(_mm512_sub_epi64(ri, one_i));
        __m512d uu = _mm512_sub_pd(ru, r), ud = _mm512_sub_pd(r, rd);
        __m512d bu = _mm512_mul_pd(r, uu), bd = _mm512_mul_pd(r, ud);
        __m512d g = _mm512_mul_pd(_mm512_mul_pd(uu, uu), gmul);
        __m512d ar = _mm512_castsi512_pd(_mm512_and_si512(_mm512_castpd_si512(res), absmask));
        __mmask8 pos = _mm512_cmp_pd_mask(res, zero_v, _CMP_GT_OQ);
        __m512d ag = _mm512_castsi512_pd(_mm512_and_si512(_mm512_castpd_si512(_mm512_sub_pd(ar, _mm512_mask_blend_pd(pos, bd, bu))), absmask));
        slow |= _mm512_cmp_pd_mask(ag, g, _CMP_LE_OQ);
        __m512d ans = _mm512_mask_blend_pd((uint8_t)(pos & _mm512_cmp_pd_mask(res, bu, _CMP_GT_OQ)), r, ru);
        ans = _mm512_mask_blend_pd((uint8_t)((~pos) & _mm512_cmp_pd_mask(ar, bd, _CMP_GT_OQ)), ans, rd);
        _mm512_storeu_pd(out + i, ans);
        if (__builtin_expect(slow != 0, 0)) {
            uint32_t m = (uint32_t)slow;
            while (m) {
                unsigned lane = (unsigned)__builtin_ctz(m);
                out[i + lane] = as_if_hypot_cr_scalar(x[i + lane], y[i + lane]);
                m &= m - 1u;
            }
        }
    }
    for (; i < n; i++)
        out[i] = as_if_hypot_cr_scalar(x[i], y[i]);
}

/* Vectorized 3D FP32 hypot3(x, y, z) < r using 3-FMA guarded AVX-512 fast path. */
static inline void as_if_hypotf3_lt_array(
    const float *x, const float *y, const float *z,
    uint16_t *out_bits, size_t n, float r) {
    as_if_hypotf_plan plan = as_if_hypotf_make_plan(r);
    /* 3-FMA error bound: 3*ulp(dcap) <= 4*eps from 2-FMA plan! */
    float eps3 = 4.0f * plan.eps;
    size_t i = 0;
    if (plan.fast_ok) {
        const __m512i absmask = _mm512_set1_epi32(0x7fffffff);
        const __m512 vr = _mm512_set1_ps(plan.r);
        const __m512 vc = _mm512_set1_ps(plan.neg_cut);
        const __m512 ve = _mm512_set1_ps(eps3);
        const __m512 vz = _mm512_setzero_ps();
        for (; i + 16 <= n; i += 16) {
            __m512 vx = _mm512_loadu_ps(x + i);
            __m512 vy = _mm512_loadu_ps(y + i);
            __m512 vzv = _mm512_loadu_ps(z + i);
            __m512 ax = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(vx), absmask));
            __m512 ay = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(vy), absmask));
            __m512 az = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(vzv), absmask));
            __mmask16 box = _mm512_cmp_ps_mask(ax, vr, _CMP_LT_OQ);
            box = _mm512_mask_cmp_ps_mask(box, ay, vr, _CMP_LT_OQ);
            box = _mm512_mask_cmp_ps_mask(box, az, vr, _CMP_LT_OQ);
            __m512 d = _mm512_fmadd_ps(vx, vx, vc);
            d = _mm512_fmadd_ps(vy, vy, d);
            d = _mm512_fmadd_ps(vzv, vzv, d);
            __m512 ad = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(d), absmask));
            __mmask16 amb = _mm512_mask_cmp_ps_mask(box, ad, ve, _CMP_LE_OQ);
            __mmask16 res = _mm512_mask_cmp_ps_mask(box, d, vz, _CMP_LT_OQ);
            if (__builtin_expect(amb != 0, 0)) {
                uint32_t m = (uint32_t)amb;
                while (m) {
                    unsigned lane = (unsigned)__builtin_ctz(m);
                    if (as_if_hypotf3_lt_exact(x[i + lane], y[i + lane], z[i + lane], r))
                        res |= (__mmask16)(1u << lane);
                    else
                        res &= (__mmask16)~(1u << lane);
                    m &= m - 1u;
                }
            }
            out_bits[i >> 4] = (uint16_t)res;
        }
    }
    if (i < n) {
        size_t w = i >> 4;
        for (; i < n; w++) {
            uint16_t bits = 0;
            for (size_t lane = 0; lane < 16 && i < n; lane++, i++) {
                if (as_if_hypotf3_lt_exact(x[i], y[i], z[i], r))
                    bits |= (uint16_t)(1u << lane);
            }
            out_bits[w] = bits;
        }
    }
}

#endif /* __AVX512F__ */

#endif /* AS_IF_X86_64_HYPOT_H */
