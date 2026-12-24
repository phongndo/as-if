/* Inputs for asinh, acosh and atanh, and their comparison with MPFR. */
#ifndef ASIF_MATH64_ARC_CASES_H
#define ASIF_MATH64_ARC_CASES_H

#include "tests/kernels/math64/near.h"
#include "kernels/math64/hyper_side.h"

/* Count the exact comparisons. */
static unsigned long long exact_calls;
#define asif_m64_hyper_above(...) (exact_calls++, asif_m64_hyper_above(__VA_ARGS__))
#include "kernels/math64/arc_core.h"
#undef asif_m64_hyper_above

/* A function, its inverse, the kind of the inverse in hyper_side.h, the words between which the
 * function is computed, and the point where it is 0. */
typedef struct {
    const char *name;
    double (*of)(double);
    mpfr_unary reference, inverse;
    uint32_t kind;
    uint64_t least, end;
    double zero;
} Target;

static const Target target;

static void one(uint64_t u) {
    double x = U2D(u);
    compare64(target.name, D2U(target.of(x)), D2U(reference(target.reference, x)), &u, 1);
}

static void both(uint64_t u) {
    one(u);
    one(u ^ 1ull << 63);
}

static void around(uint64_t u, uint64_t n) {
    for (uint64_t i = 0; i < 2 * n + 1; i++) both(u - n + i);
}

/* The exact step also where the fast path decides. */
static void exact(uint64_t u) {
    mpfr_t a, r;
    mpfr_inits2(53, a, r, (mpfr_ptr)0);
    mpfr_set_d(a, U2D(u), MPFR_RNDN);
    target.reference(r, a, MPFR_RNDZ);
    uint64_t c = D2U(mpfr_get_d(r, MPFR_RNDN));
    compare64("the exact step", asif_m64_arc_near(target.kind, u, c),
              D2U(reference(target.reference, U2D(u))), &u, 1);
    mpfr_clears(a, r, (mpfr_ptr)0);
}

/* A word of the domain: any one, or one with a random exponent and few bits, or one from 2^-26 to 1
 * away from the point where the function is 0. */
static uint64_t word(void) {
    uint64_t r = rng() % 4;
    if (r < 2) return D2U(target.zero + U2D(0x3e50000000000000 + rng() % (26ull << 52)));
    uint64_t u = target.least + rng() % (target.end - target.least);
    return r == 2 ? u : (u >> 40 << 40) + target.least % (1ull << 40);
}

static int run(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 100000);
    for (size_t i = 0; i < COUNT(EDGES64); i++) both(EDGES64[i]);
    for (uint64_t e = 0; e < 2048; e++) around(e << 52, 3);
    around(target.least, 2000);
    around(target.end, 2000);
    around(0x3ff0000000000000, 2000);
    for (int i = 0; i < 52; i++) {
        around(0x3ff0000000000000 + (1ull << i), 3);
        around(0x3ff0000000000000 - (1ull << i), 3);
        around(1ull << i, 3);
    }
    for (unsigned long long i = 0; i < n / 10; i++) exact(word());
    uint64_t low = D2U(reference(target.reference, U2D(target.least)));
    uint64_t high = D2U(reference(target.reference, U2D(target.end - 1)));
    for (unsigned long long i = 0; i < n; i++) {
        both(rng());
        both(word());
        /* The word whose value is closest to a midpoint of the results. */
        uint64_t c = low + rng() % (high - low);
        both(D2U(before_midpoint(target.inverse, c)));
    }
    /* Values that need the exact step. */
    for (unsigned long long i = 0; i < n / 100 + 1; i++)
        search(target.reference, word(), 4096, 9, one);
    exact_calls = 0;
    for (unsigned long long i = 0; i < n / 1000 + 1; i++)
        search(target.reference, word(), 1 << 18, 17, one);
    printf("%s: %llu inputs needed the exact comparison\n", target.name, exact_calls);
    int status = report(target.name, 4 * n);
    if (status == 0 && exact_calls == 0) {
        printf("%s: no exact comparison\n", target.name);
        return 1;
    }
    return status;
}

#endif
