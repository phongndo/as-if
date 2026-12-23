/* Shared parts of the tests of sinpi, cospi, sin and cos: references, inputs next to a midpoint, and
 * checks of the parts that a correct result alone does not test. */
#ifndef ASIF_MATH64_TRIG_TEST_H
#define ASIF_MATH64_TRIG_TEST_H

#include "tests/kernels/math64/check.h"
#include "kernels/math64/trig_core.h"

typedef int (*unary)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);

/* |f(x)|, rounded toward zero, and whether something was cut off. */
static int magnitude(mpfr_ptr out, unary f, double x) {
    mpfr_t a;
    mpfr_init2(a, 53);
    mpfr_set_d(a, x, MPFR_RNDN);
    int t = f(out, a, MPFR_RNDZ);
    mpfr_abs(out, out, MPFR_RNDZ);
    mpfr_clear(a);
    return t;
}

/* The correct result for a finite x. */
static double reference(unary f, double x) {
    mpfr_t a, r;
    mpfr_init2(a, 53);
    mpfr_init2(r, PRECISION);
    mpfr_set_d(a, x, MPFR_RNDN);
    int t = f(r, a, MPFR_RNDZ);
    double d = to_double(r, t);
    mpfr_clears(a, r, (mpfr_ptr)0);
    return d;
}

/* The code of the largest number that is at most |f(x)|, for |f(x)| < 1. */
static uint64_t code_below(unary f, double x) {
    mpfr_t r;
    mpfr_init2(r, PRECISION);
    magnitude(r, f, x);
    uint64_t c = D2U(mpfr_get_d(r, MPFR_RNDZ));
    mpfr_clear(r);
    return c;
}

/* Whether hi + lo = 2^k |f(x)| but for a relative error of 2^-bits. */
static int accurate(asif_m64_dd p, unary f, double x, int k, double bits) {
    mpfr_t r, s;
    mpfr_inits2(300, r, s, (mpfr_ptr)0);
    magnitude(r, f, x);
    mpfr_mul_2si(r, r, k, MPFR_RNDN);
    mpfr_set_d(s, p.hi, MPFR_RNDN);
    mpfr_add_d(s, s, p.lo, MPFR_RNDN);
    mpfr_sub(s, s, r, MPFR_RNDN);
    mpfr_div(s, s, r, MPFR_RNDN);
    double e = fabs(mpfr_get_d(s, MPFR_RNDA));
    mpfr_clears(r, s, (mpfr_ptr)0);
    return e <= exp2(-bits);
}

/* Count a check of a part, and report a failure like a wrong result. */
static void (part)(int ok, const char *name, double x) {
    tested++;
    if (!ok && wrong++ < 10) printf("%s fails for %a\n", name, x);
}

static void at(const char *name, double x) { note(name, (uint64_t[]){D2U(x)}, 1); }
#define part(ok, name, x) (at(name, x), (part)(ok, name, x))

/* A number x whose f(x) is close to the midpoint after the code c. */
static double before_midpoint(unary inverse, uint64_t c) {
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

/* The fraction of |f(x)| in units of the last place of a result near `like`, times 2^64. */
static uint64_t fraction(unary f, double x, double like) {
    mpfr_t r;
    mpz_t n;
    mpfr_init2(r, 320);
    mpz_init(n);
    magnitude(r, f, x);
    int e = (int)(D2U(like) >> 52 & 0x7ff);
    mpfr_mul_2si(r, r, 64 + 1075 - (e == 0 ? 1 : e), MPFR_RNDN);
    mpfr_get_z(n, r, MPFR_RNDD);
    mpz_fdiv_r_2exp(n, n, 64);
    uint64_t v = mpz_get_ui(n);
    mpfr_clear(r);
    mpz_clear(n);
    return v;
}

/* Call `one` for those of the `count` words from x on whose value lies within 2^-close units in the
 * last place of a midpoint. The value is a polynomial of degree 2 there. */
static void search(unary f, uint64_t x, uint64_t count, int close, void (*one)(uint64_t)) {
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

static void around(void (*one)(uint64_t), uint64_t x, uint64_t n) {
    for (uint64_t i = 0; i <= 2 * n; i++) one(x - n + i);
}

/* A word with an exponent from `least` on and either sign. */
static uint64_t word(uint64_t least, uint64_t count) {
    return (rng() & 0x800fffffffffffff) | (least + rng() % count) << 52;
}

/* Random numbers that need the exact step are rare. */
static unsigned long long asked, unsure;
static int rare(const char *name) {
    printf("%s: %llu of %llu numbers need the exact step\n", name, unsure, asked);
    return unsure <= asked / 2000 + 5;
}

#endif
