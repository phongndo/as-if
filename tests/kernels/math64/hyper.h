/* The test of expm1, log1p, sinh, cosh or tanh against MPFR: edges, random words, inputs near a
 * midpoint of the result, and the borders where the program changes its way.
 *
 * A test defines FUNCTION, the name in C, and INVERSE, the name of the inverse in MPFR. The inputs
 * of interest lie between LEFT and RIGHT. */
#ifndef ASIF_MATH64_HYPER_TEST_H
#define ASIF_MATH64_HYPER_TEST_H

#include "tests/kernels/math64/near.h"

/* Count the exact comparisons. */
static unsigned long long exact_calls;
#include "kernels/math64/hyper_side.h"
#define asif_m64_hyper_above(...) (exact_calls++, asif_m64_hyper_above(__VA_ARGS__))
#include "kernels/math64/hyper_near.h"

#define JOIN2(a, b, c) a##b##c
#define JOIN(a, b, c) JOIN2(a, b, c)
#define TEXT2(a) #a
#define TEXT(a) TEXT2(a)
#define NAME TEXT(FUNCTION)
#define FORWARD JOIN(mpfr_, FUNCTION, )
#define BACKWARD JOIN(mpfr_, INVERSE, )
#define TESTED JOIN(as_if_, FUNCTION, _cr)

static inline double TESTED(double x);

/* Whether the pair is f(x) up to the part 2^-bits of it, and has a small second word. */
static int accurate(asif_m64_dd p, mpfr_unary f, double x, double bits) {
    mpfr_t a, r, d;
    mpfr_init2(a, 53);
    mpfr_inits2(300, r, d, (mpfr_ptr)0);
    mpfr_set_d(a, x, MPFR_RNDN);
    f(r, a, MPFR_RNDN);
    mpfr_sub_d(d, r, p.hi, MPFR_RNDN);
    mpfr_sub_d(d, d, p.lo, MPFR_RNDN);
    mpfr_div(d, d, r, MPFR_RNDN);
    double e = fabs(mpfr_get_d(d, MPFR_RNDA));
    mpfr_clears(a, r, d, (mpfr_ptr)0);
    return e < exp2(-bits) && fabs(p.lo) <= 0x1p-48 * fabs(p.hi);
}

/* Count a check of a part, and report a failure like a wrong result. */
static void part(int ok, const char *name, double x) {
    tested++;
    if (!ok && wrong++ < 10) printf("%s fails for %a\n", name, x);
}

/* Record the input before evaluating the expression that can fail. */
#define part(ok, name, x) \
    (note(name, (uint64_t[]){D2U(x)}, 1), (part)(ok, name, x))

static double wanted(double x) {
    mpfr_t a, r;
    mpfr_init2(a, 53);
    mpfr_init2(r, PRECISION);
    mpfr_set_d(a, x, MPFR_RNDN);
    int t = FORWARD(r, a, MPFR_RNDZ);
    double d = mpfr_nan_p(r) ? NAN : to_double(r, t);
    mpfr_clears(a, r, (mpfr_ptr)0);
    return d;
}

static void one(uint64_t x) {
    compare64(NAME, D2U(TESTED(U2D(x))), D2U(wanted(U2D(x))), &x, 1);
}

static void around(uint64_t x, uint64_t n) {
    for (uint64_t i = 0; i <= 2 * n; i++) one(x - n + i);
}

static void both(uint64_t x, uint64_t n) {
    around(x, n);
    around(x ^ 1ull << 63, n);
}

/* An input with an exponent from -56 to 9, or one of an even spread. */
static double inside(void) {
    for (;;) {
        double x = (double)(rng() >> 11) * 0x1p-53 * (RIGHT - LEFT) + LEFT;
        if (rng() & 1) x = U2D((rng() & 0x800fffffffffffff) | (0x3c7 + rng() % 66) << 52);
        if (x > LEFT && x < RIGHT) return x;
    }
}

/* Inputs next to the one whose result is the midpoint after the code c. */
static void near(uint64_t c) { both(D2U(before_midpoint(BACKWARD, c)), 1); }

/* `pieces` checks the parts of the function for one input of interest. */
static int run(const double *borders, size_t count, void (*pieces)(double),
               unsigned long long n) {
    const uint64_t minus = 1ull << 63, unity = 0x3ff0000000000000;
    for (size_t i = 0; i < COUNT(EDGES64); i++) both(EDGES64[i], 3);
    for (size_t i = 0; i < count; i++) both(D2U(borders[i]), 1000);
    /* Powers of two, where the distance to one neighbor changes. */
    for (uint64_t e = 1; e < 0x7ff; e++) both(e << 52, 3);
    for (unsigned long long i = 0; i < n; i++) {
        double x = inside();
        one(rng());
        one(D2U(x));
        pieces(x);
        /* A midpoint next to 1 or -1, one of any size, and one for an input of interest. */
        uint64_t w = rng() >> 12 >> rng() % 52, s = rng() & minus;
        near((unity + w) | s);
        near((unity - 1 - w) | s);
        near(rng() % 0x7fefffffffffffff | s);
        near(D2U(wanted(inside())) - (rng() & 1));
    }
    unsigned long long before = exact_calls;
    for (unsigned long long i = 0; i < n; i++) one(D2U(inside()));
    before = exact_calls - before;
    printf("%s: %llu of %llu random inputs need the exact comparison\n", NAME, before, n);
    if (before > n / 500 + 5) return 1;
    for (unsigned long long i = 0; i < n / 200; i++)
        search(FORWARD, D2U(inside()), 1 << 20, 16, one);
    printf("%s: %llu exact comparisons\n", NAME, exact_calls);
    if (wrong == 0 && exact_calls < n / 50) {
        printf("%s: too few of them\n", NAME);
        return 1;
    }
    return report(NAME, 10 * n);
}

#endif
