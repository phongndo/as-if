/* Inputs whose function value is close to a midpoint, for functions of one binary64 number. */
#ifndef ASIF_MATH64_NEAR_H
#define ASIF_MATH64_NEAR_H

#include "tests/kernels/math64/check.h"

typedef int (*mpfr_unary)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);

/* The correct result. */
static double reference(mpfr_unary f, double x) {
    mpfr_t a, r;
    mpfr_init2(a, 53);
    mpfr_init2(r, PRECISION);
    mpfr_set_d(a, x, MPFR_RNDN);
    int t = f(r, a, MPFR_RNDZ);
    double d = to_double(r, t);
    mpfr_clears(a, r, (mpfr_ptr)0);
    return d;
}

/* The nearest double to the input whose value is the midpoint after the code c. */
static double before_midpoint(mpfr_unary inverse, uint64_t c) {
    mpfr_t z, a;
    mpfr_init2(z, 64);
    mpfr_init2(a, PRECISION);
    mpfr_set_d(z, U2D(c), MPFR_RNDN);
    mpfr_set_d(a, U2D(c + 1), MPFR_RNDN);
    mpfr_add(z, z, a, MPFR_RNDN);
    mpfr_div_2ui(z, z, 1, MPFR_RNDN);
    inverse(a, z, MPFR_RNDN);
    double x = mpfr_get_d(a, MPFR_RNDN);
    mpfr_clears(z, a, (mpfr_ptr)0);
    return x;
}

/* The fraction of f(x) in units of the last place of a result near `like`, times 2^64. */
static uint64_t fraction(mpfr_unary f, double x, double like) {
    mpfr_t a, r;
    mpz_t n;
    mpfr_init2(a, 53);
    mpfr_init2(r, 320);
    mpz_init(n);
    mpfr_set_d(a, x, MPFR_RNDN);
    f(r, a, MPFR_RNDN);
    int e = (int)(D2U(like) >> 52 & 0x7ff);
    mpfr_mul_2si(r, r, 64 + 1075 - (e == 0 ? 1 : e), MPFR_RNDN);
    mpfr_get_z(n, r, MPFR_RNDD);
    mpz_fdiv_r_2exp(n, n, 64);
    uint64_t v = mpz_get_ui(n);
    mpfr_clears(a, r, (mpfr_ptr)0);
    mpz_clear(n);
    return v;
}

/* Call `one` for those of the `count` words from the word x on whose value lies within 2^-close
 * units in the last place of a midpoint. The value is a polynomial of degree 2 here, and its
 * differences modulo 1 are integers modulo 2^64. */
static void search(mpfr_unary f, uint64_t x, uint64_t count, int close, void (*one)(uint64_t)) {
    double y = reference(f, U2D(x));
    uint64_t v = fraction(f, U2D(x), y);
    uint64_t v1 = fraction(f, U2D(x + 1), y), v2 = fraction(f, U2D(x + 2), y);
    uint64_t d = v1 - v, dd = v2 - 2 * v1 + v, r = 1ull << (64 - close);
    for (uint64_t i = 0; i < count; i++) {
        if (v - (1ull << 63) + r <= 2 * r) one(x + i);
        v += d;
        d += dd;
    }
}

#endif
