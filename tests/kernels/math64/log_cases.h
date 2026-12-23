/* Inputs for a logarithm, and its comparison with MPFR. A test defines `target` with these. */
#ifndef ASIF_MATH64_LOG_CASES_H
#define ASIF_MATH64_LOG_CASES_H

#include "tests/kernels/math64/check.h"
#include "kernels/math64/ln_side.h"

/* Count the exact comparisons. */
static unsigned long long exact_calls;
#define asif_m64_ln_side(...) (exact_calls++, asif_m64_ln_side(__VA_ARGS__))
#include "kernels/math64/log_round.h"
#undef asif_m64_ln_side

typedef struct {
    const char *name;
    double (*of)(double);
    int (*reference)(mpfr_t, mpfr_srcptr, mpfr_rnd_t);
} Target;

static void one(const Target *t, uint64_t u) {
    double x = U2D(u), want;
    if (isnan(x)) {
        want = x;
    } else {
        mpfr_t a, r;
        mpfr_init2(a, 53);
        mpfr_init2(r, PRECISION);
        mpfr_set_d(a, x, MPFR_RNDN);
        int inexact = t->reference(r, a, MPFR_RNDZ);
        want = mpfr_nan_p(r) ? NAN : to_double(r, inexact);
        /* MPFR returns +0 for x = 1. */
        mpfr_clears(a, r, (mpfr_ptr)0);
    }
    compare64(t->name, D2U(t->of(x)), D2U(want), &u, 1);
}

static void around(const Target *t, uint64_t u, uint64_t n) {
    for (uint64_t i = 0; i < 2 * n + 1; i++) one(t, u - n + i);
}

/* The least j with l <= a*j mod m <= r, or -1. For l <= r < m. */
static __int128 first_in(__int128 a, __int128 m, __int128 l, __int128 r) {
    if (l == 0) return 0;
    if (a == 0) return -1;
    if (2 * a > m) return first_in(m - a, m, m - r, m - l);
    __int128 c = (l + a - 1) / a;
    if (a * c <= r) return c;
    __int128 y = first_in((a - m % a) % a, a, l % a, r % a);
    return y < 0 ? -1 : (l + m * y + a - 1) / a;
}

/* The part of x/unit after the point, in units of 2^-62. */
static uint64_t part(mpfr_srcptr x, long unit) {
    mpfr_t s, f;
    mpfr_inits2(400, s, f, (mpfr_ptr)0);
    mpfr_mul_2si(s, x, -unit, MPFR_RNDN);
    mpfr_floor(f, s);
    mpfr_sub(s, s, f, MPFR_RNDN);
    mpfr_mul_2ui(s, s, 62, MPFR_RNDN);
    uint64_t v = mpfr_get_ui(s, MPFR_RNDZ);
    mpfr_clears(s, f, (mpfr_ptr)0);
    return v;
}

/* Among the 2^bits doubles from u, on which the function is almost linear, one whose logarithm is
 * within about 2^-bits units in the last place of a midpoint. */
static void hard(const Target *t, uint64_t u, int bits) {
    uint64_t n = 1ull << bits;
    mpfr_t a, b, c;
    mpfr_inits2(400, a, b, c, (mpfr_ptr)0);
    mpfr_set_d(c, U2D(u), MPFR_RNDN);
    t->reference(a, c, MPFR_RNDN);
    mpfr_set_d(c, U2D(u + n), MPFR_RNDN);
    t->reference(b, c, MPFR_RNDN);
    if (mpfr_regular_p(a) && mpfr_regular_p(b)) {
        long unit = mpfr_get_exp(a) - 53;
        const uint64_t all = 1ull << 62;
        uint64_t start = part(a, unit) + all / 2;
        mpfr_sub(b, b, a, MPFR_RNDN);
        mpfr_div_2ui(b, b, (unsigned long)bits, MPFR_RNDN);
        uint64_t slope = part(b, unit), near = all >> bits;
        uint64_t lo = (2 * all - start - near) % all;
        __int128 j = lo + 2 * near >= all ? 0 : first_in(slope, all, lo, lo + 2 * near);
        if (j >= 0 && j < (__int128)n) one(t, u + (uint64_t)j);
    }
    mpfr_clears(a, b, c, (mpfr_ptr)0);
}

static int run(const Target *t, unsigned long long n) {
    const uint64_t unit = 0x0010000000000000, unity = 0x3ff0000000000000;
    for (size_t i = 0; i < COUNT(EDGES64); i++) {
        one(t, EDGES64[i]);
        one(t, EDGES64[i] | 1ull << 63);
    }
    /* Next to 1, and next to the powers of 2. */
    around(t, unity, 5000);
    for (int i = 0; i < 52; i++) {
        around(t, unity + (1ull << i), 2);
        around(t, unity - (1ull << i), 2);
        around(t, 1ull << i, 2);
    }
    for (uint64_t e = 1; e < 2047; e++) around(t, e * unit, 2);
    /* The ends of the cells of the table. */
    for (uint64_t i = 0; i < 128; i++) {
        around(t, unity + (i << 45), 4);
        around(t, unity - unit + (i << 45), 4);
        around(t, (rng() % 2046 + 1) * unit + (i << 45), 4);
    }
    for (unsigned long long i = 0; i < n; i++) {
        uint64_t r = rng();
        one(t, r % (2047 * unit));
        one(t, r >> (12 + rng() % 52));                                /* Subnormal. */
        one(t, unity - unit + r % (2 * unit));                         /* In [1/2, 2]. */
        one(t, unity + (r >> 1 >> (11 + rng() % 52)) * (r & 1 ? 1 : -1ull)); /* Close to 1. */
        hard(t, r % (2046 * unit), 20);
        hard(t, unity - unit + rng() % (2 * unit), 14);
        hard(t, unity + (rng() >> 1 >> (17 + rng() % 30)) * (r & 1 ? 1 : -1ull), 10);
    }
    printf("%s: %llu inputs needed the exact comparison\n", t->name, exact_calls);
    int wrong = report(t->name, 4 * n);
    if (wrong == 0 && exact_calls < n / 4) {
        printf("%s: too few of them\n", t->name);
        return 1;
    }
    return wrong;
}

#endif
