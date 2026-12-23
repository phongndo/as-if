/* The test of sin or cos. FUNCTION is the name and COSINE the argument of the shared parts. */
#include "tests/kernels/math64/trig.h"
#include "kernels/math64/sin.h"
#include "kernels/math64/cos.h"

#define JOIN2(a, b, c) a##b##c
#define JOIN(a, b, c) JOIN2(a, b, c)
#define TEXT2(a) #a
#define TEXT(a) TEXT2(a)
#define NAME TEXT(FUNCTION)
#define MPFR JOIN(mpfr_, FUNCTION, )
#define ARC JOIN(mpfr_a, FUNCTION, )

static void one(uint64_t w) {
    double x = U2D(w);
    double want = !isfinite(x) ? NAN : COSINE == 0 && x == 0 ? x : reference(MPFR, x);
    compare64(NAME, D2U(JOIN(as_if_, FUNCTION, _cr)(x)), D2U(want), &w, 1);
}

/* The parts, for x >= 2^-26. */
static void inside(double x, int exact) {
    uint64_t u = D2U(x);
    at("the parts of " NAME, x);
    if (exact) {
        uint64_t c = code_below(MPFR, x);
        part(asif_m64_trig_near(COSINE, u, c) == D2U(fabs(reference(MPFR, x))), "the exact step", x);
    }
    asif_m64_angle t = asif_m64_quarter_turns(COSINE, u);
    asif_m64_dd p = asif_m64_sine_core(t.r.hi, t.r.lo, t.j);
    part(accurate(p, MPFR, x, 0, 66.5), "the core", x);
    asked++;
    unsure += asif_m64_sine_round(p).sure == 0;
}

static void both(uint64_t w) {
    one(w);
    one(w ^ 1ull << 63);
    if (w >= 0x3e50000000000000 && w < 0x7ff0000000000000) inside(U2D(w), 0);
}

/* The number next to k * pi/2 * 2^e, and the angle v before or after it. */
static double turned(uint64_t k, long e, double v) {
    mpfr_t p;
    mpfr_init2(p, 1300);
    mpfr_const_pi(p, MPFR_RNDN);
    mpfr_mul_ui(p, p, k, MPFR_RNDN);
    mpfr_mul_2si(p, p, e - 1, MPFR_RNDN);
    mpfr_add_d(p, p, v, MPFR_RNDN);
    double x = fabs(mpfr_get_d(p, MPFR_RNDN));
    mpfr_clear(p);
    return x;
}

/* The number of the binade with the exponent e that is closest to a multiple of pi/2: a multiple of
 * the denominator of a convergent of 2^e * 2/pi. All its accuracy has to come from the reduction. */
static void closest(int e) {
    mpfr_t p;
    mpz_t a, b, c, q0, q1;
    mpfr_init2(p, 1400);
    mpz_inits(a, b, c, q0, q1, (mpz_ptr)0);
    mpfr_const_pi(p, MPFR_RNDN);
    mpfr_ui_div(p, 2, p, MPFR_RNDN);
    mpfr_mul_2si(p, p, e + 200, MPFR_RNDN);
    mpfr_get_z(b, p, MPFR_RNDD);
    mpz_fdiv_r_2exp(b, b, 200);
    mpz_setbit(a, 200);
    mpz_set_ui(q1, 1);
    /* a and b are the remainders of Euclid's algorithm, and q0 and q1 the denominators. */
    for (;;) {
        mpz_fdiv_qr(c, a, a, b);
        mpz_addmul(q0, c, q1);
        if (mpz_sizeinbase(q0, 2) > 53) break;
        mpz_swap(a, b);
        mpz_swap(q0, q1);
    }
    uint64_t m = mpz_get_ui(q1), k = ((1ull << 52) + m - 1) / m;
    double x = ldexp((double)(m * k), e);
    both(D2U(x));
    asif_m64_angle t = asif_m64_quarter_turns(COSINE, D2U(x));
    if (t.j == 0) part(accurate(t.r, MPFR, x, 0, 73), "the reduction", x);
    mpfr_clear(p);
    mpz_clears(a, b, c, q0, q1, (mpz_ptr)0);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 200000);
    for (size_t i = 0; i < COUNT(EDGES64); i++) around(both, EDGES64[i], 3);
    around(both, 0x3e40000000000000, 1000);
    around(both, 0x3e50000000000000, 1000);
    around(both, 0x3e60000000000000, 1000);
    /* The closest number to a multiple of pi/2, multiples of it, and close ones of other sizes. */
    static const double CLOSE[] = {
        6381956970095103.0 * 0x1p797, 6381956970095103.0 * 0x1p798, 0x1.921fb54442d18p+0,
        0x1.921fb54442d18p+1, 0x1.2d97c7f3321d2p+2, 0x1.921fb54442d18p+30, 0x1.6ac5b262ca1ffp+849,
    };
    for (size_t i = 0; i < COUNT(CLOSE); i++) around(both, D2U(CLOSE[i]), 2);
    for (uint64_t k = 1; k <= 4096; k++) {
        around(both, D2U(turned(k, 0, 0)), 1);
        around(both, D2U(turned(k, -9, 0)), 1); /* The borders of the table steps. */
    }
    for (int e = -50; e < 972; e++) closest(e);
    for (int e = 1; e < 2047; e++) around(both, (uint64_t)e << 52, 2);
    for (unsigned long long i = 0; i < n; i++) {
        both(rng() & ~0ull >> 1);
        both(word(1023 - 30, 34) & ~0ull >> 1);
        both(word(1023 - 30, 80) & ~0ull >> 1);
        if (i % 16 == 0) inside(U2D(word(1023 - 26, 1040) & ~0ull >> 1), 1);
        if (i % 4 == 0) both(D2U(turned(rng() >> 11, (long)(rng() % 950), 0)));
        double x = before_midpoint(ARC, 0x3e50000000000000 + rng() % 0x01a0000000000000);
        if (x >= 0x1p-26) around(one, D2U(x), 1);
        x = before_midpoint(ARC, 0x3fefffffffffffff - (rng() >> 12 >> rng() % 52));
        around(one, D2U(x), 1);
        around(one, D2U(turned(rng() % 64, 1, x)), 1);
        around(one, D2U(turned(rng() % 64, 1, -x)), 1);
    }
    for (unsigned long long i = 0; i < n / 2000; i++) {
        search(MPFR, word(1023 - 26, 26), 1 << 20, 13, one);
        search(MPFR, word(1023 - 3, 5), 1 << 20, 13, one);
        search(MPFR, word(1023 + 2, 1000), 1 << 20, 13, one);
    }
    return report(NAME, 10 * n) | !rare(NAME);
}
