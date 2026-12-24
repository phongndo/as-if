// defect: s.lo + (x.lo + y.lo) => s.lo + (x.lo - y.lo)
// defect: fma(x.lo, a, p.lo) => p.lo
// defect: fma(x.hi, y.lo, fma(x.lo, y.hi, p.lo)) => fma(x.lo, y.hi, p.lo)
// defect: fma(-q, y.lo, r + x.lo) => r + x.lo
// defect: double r = fma(-q, y.hi, x.hi); => double r = x.hi - q * y.hi;
// defect: (e + x.lo) * 0.5 / r => (e + x.lo) / r
// defect: fma(-r, r, x.hi) => 0.0
// defect: return asif_m64_fast_two_sum(x.hi, x.lo); => return x;
// defect dd_round.h: p.lo - e => p.lo
// defect dd_round.h: p.lo + e => p.lo
// defect dd_round.h: f.v >> bits => f.v >> (bits + 12)
// defect dd_round.h: f.v - e, f.e + k => f.v - e, f.e
// defect dd_round.h: asif_m64_fast_two_sum(p.hi, p.lo) => p
// defect dd_round.h: c == d ? 1 : 0 => c <= d
// undefined dd_round.h [shift exponent]: f.v >> bits => f.v >> (bits + 64)
/* dd: the operations on double-doubles against MPFR, with the bounds of the theorems in
 * real/AsIfReal/Math64/DdOps.lean, and the rounding step for numbers near midpoints. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/dd.h"
#include "kernels/math64/dd_round.h"

enum { BITS = 1200 };
static const double U = 0x1p-53, MORE = 1 + 0x1p-20;

static void (part)(int ok, const char *name) {
    tested++;
    if (!ok && wrong++ < 10) {
        printf("%s fails for", name);
        for (int i = 0; i < noted_count; i++) printf(" %a", U2D(noted_words[i]));
        printf("\n");
    }
}
#define part(name, ok, ...) \
    (note(name, (uint64_t[]){__VA_ARGS__}, (int)COUNT(((uint64_t[]){__VA_ARGS__}))), (part)(ok, name))
#define WORDS(p) D2U((p).hi), D2U((p).lo)

static void set(mpfr_ptr r, asif_m64_dd x) {
    mpfr_set_d(r, x.hi, MPFR_RNDN);
    mpfr_add_d(r, r, x.lo, MPFR_RNDN);
}

/* Whether p is z with a relative error of at most `error`, and a low word of at most `low`. */
static int close_to(asif_m64_dd p, mpfr_srcptr z, double error, double low) {
    mpfr_t d;
    mpfr_init2(d, BITS);
    set(d, p);
    mpfr_sub(d, d, z, MPFR_RNDN);
    mpfr_div(d, d, z, MPFR_RNDN);
    double e = fabs(mpfr_get_d(d, MPFR_RNDA));
    mpfr_clear(d);
    return e <= error && fabs(p.lo) <= low * fabs(p.hi);
}

/* A number with an exponent of at most `size`, and a low word of at most `low` times the high one. */
static double draw(int size) {
    double m = 1 + (double)(rng() >> 12 & ~0ull << rng() % 52) * 0x1p-52;
    return ldexp(rng() & 1 ? m : -m, (int)(rng() % (2 * (uint64_t)size + 1)) - size);
}

static asif_m64_dd draw_dd(int size, double low) {
    double x = draw(size), r = (double)(int64_t)rng() * 0x1p-63;
    if (rng() % 4 == 0) r = rng() & 1 ? 1 : -1;
    return (asif_m64_dd){x, x * r * low * (1 - 0x1p-50)};
}

static void operations(void) {
    double k = ldexp(1, -(int)(30 + rng() % 24)), n = ldexp(1, -(int)(30 + rng() % 24));
    asif_m64_dd x = draw_dd(399, k), y = draw_dd(399, n);
    double a = draw(399);
    mpfr_t p, q, z;
    mpfr_inits2(BITS, p, q, z, (mpfr_ptr)0);
    set(p, x);
    set(q, y);
    mpfr_mul(z, p, q, MPFR_RNDN);
    part("asif_m64_dd_mul", close_to(asif_m64_dd_mul(x, y), z, MORE * (k * n + (2 * U + 2 * k + n) * U),
                                     MORE * (U + k + n)), WORDS(x), WORDS(y));
    mpfr_mul_d(z, p, a, MPFR_RNDN);
    part("asif_m64_dd_mul_d", close_to(asif_m64_dd_mul_d(x, a), z, MORE * (U + k) * U, MORE * (U + k)),
         WORDS(x), D2U(a));
    mpfr_div(z, p, q, MPFR_RNDN);
    part("asif_m64_dd_div", close_to(asif_m64_dd_div(x, y), z,
                                     MORE * ((U + k + n) * (2 * U + n) + (U + k) * U),
                                     MORE * (U + k + n)), WORDS(x), WORDS(y));
    part("asif_m64_dd_norm", close_to(asif_m64_dd_norm(x), p, 0, U), WORDS(x));
    /* Sums of numbers of similar and of other sizes, without cancellation. */
    asif_m64_dd v = draw_dd(60, k), w = draw_dd(60, k);
    if (v.hi * w.hi < 0) w = (asif_m64_dd){-w.hi, -w.lo};
    set(p, v);
    set(q, w);
    mpfr_add(z, p, q, MPFR_RNDN);
    part("asif_m64_dd_add", close_to(asif_m64_dd_add(v, w), z, MORE * (U + 2 * k) * U, MORE * (U + k)),
         WORDS(v), WORDS(w));
    if (x.hi < 0) x = (asif_m64_dd){-x.hi, -x.lo};
    set(p, x);
    mpfr_sqrt(z, p, MPFR_RNDN);
    part("asif_m64_dd_sqrt", close_to(asif_m64_dd_sqrt(x), z,
                                      MORE * (2 * U + k) * (2 * U + k / 4), MORE * (U + k / 2)), WORDS(x));
    mpfr_clears(p, q, z, (mpfr_ptr)0);
}

/* The code of the largest number that is at most z > 0. */
static uint64_t below(mpfr_srcptr z) {
    uint64_t c = D2U(exact_to_double(z));
    return mpfr_cmp_d(z, U2D(c)) < 0 ? c - 1 : c;
}

/* The rounding of 2^k v, given a double-double next to v, for v close to the number or midpoint after
 * the code c. */
static void rounding(uint64_t c, int bits, int k, int middle) {
    mpfr_t v, z, e;
    mpfr_inits2(BITS, v, z, e, (mpfr_ptr)0);
    mpfr_set_d(z, U2D(c), MPFR_RNDN);
    if (middle) {
        /* The number after the largest one is 2^1024 here. */
        if (c + 1 < 0x7ff0000000000000) mpfr_set_d(e, U2D(c + 1), MPFR_RNDN);
        else mpfr_set_ui_2exp(e, 1, 1024, MPFR_RNDN);
        mpfr_add(z, z, e, MPFR_RNDN);
        mpfr_div_2ui(z, z, 1, MPFR_RNDN);
    }
    /* z = z * (1 + s), with s next to the size of the allowance. */
    mpfr_set_si(e, (long)rng(), MPFR_RNDN);
    mpfr_mul_2si(e, e, -63 - bits + 4 - (int)(rng() % 10), MPFR_RNDN);
    mpfr_add_ui(e, e, 1, MPFR_RNDN);
    mpfr_mul(z, z, e, MPFR_RNDN);
    /* The step is for numbers below 2^1024 * (1 - 2^-54), which still round to infinity. */
    mpfr_set_ui_2exp(e, (1ull << 54) - 1, 1024 - 54, MPFR_RNDN);
    if (mpfr_greaterequal_p(z, e)) mpfr_set(z, e, MPFR_RNDN);
    mpfr_mul_2si(v, z, -k, MPFR_RNDN);
    /* The double-double is off by at most 9/10 * 2^-bits, and its low word is not normal. */
    double t = (double)(int64_t)rng() * 0x1p-63 * 0.89;
    if (rng() % 4 == 0) t = rng() & 1 ? 0.89 : -0.89;
    mpfr_set_d(e, t, MPFR_RNDN);
    mpfr_mul_2si(e, e, -bits, MPFR_RNDN);
    mpfr_add_ui(e, e, 1, MPFR_RNDN);
    mpfr_mul(e, e, v, MPFR_RNDN);
    asif_m64_dd p;
    int loose = bits < 66 ? 17 : bits - 49;
    p.hi = mpfr_get_d(e, MPFR_RNDN) * (1 + (double)(int64_t)rng() * 0x1p-63 * ldexp(0.9, -loose));
    mpfr_sub_d(e, e, p.hi, MPFR_RNDN);
    p.lo = mpfr_get_d(e, MPFR_RNDN);
    uint64_t want = D2U(exact_to_double(z)), at_most = below(z);
    asif_m64_guess g = asif_m64_dd_code(p, k, (uint32_t)bits);
    part("asif_m64_dd_code", g.sure ? g.c == want : g.c == at_most && g.c < 0x7ff0000000000000,
         WORDS(p), c, (uint64_t)bits, (uint64_t)(int64_t)k);
    if (k == 0) {
        g = asif_m64_dd_near(p, (uint32_t)bits);
        part("asif_m64_dd_near", g.sure ? g.c == want : g.c == at_most, WORDS(p), c, (uint64_t)bits);
    }
    mpfr_clears(v, z, e, (mpfr_ptr)0);
}

/* A number that is not next to a midpoint must be sure. */
static void sure(void) {
    double x = fabs(draw(900));
    asif_m64_guess g = asif_m64_dd_near((asif_m64_dd){x, x * 0x1p-55}, 66);
    part("asif_m64_dd_near", g.sure == 1 && g.c == D2U(x), D2U(x));
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 300000);
    for (unsigned long long i = 0; i < n; i++) {
        operations();
        sure();
        int bits = 56 + (int)(rng() % 45);
        uint64_t most = 0x7fefffffffffffff;
        /* Any normal number, subnormal ones, and the border of overflow. */
        uint64_t c = 0x0800000000000000 + rng() % 0x7600000000000000;
        rounding(c, bits, 0, i & 1);
        int e = (int)(c >> 52) - 1023;
        rounding(c, bits, e + 890 - (int)(rng() % 1880), i & 1);
        c = 1 + (rng() >> 11 >> rng() % 53);
        rounding(c, bits, -1040 - (int)(rng() % 900), i & 1);
        rounding(most - (rng() >> 12 >> rng() % 52), bits, 30 + (int)(rng() % 1800), 1);
    }
    for (int bits = 56; bits <= 100; bits++) {
        rounding(0x7fefffffffffffff, bits, 1000, 0);
        rounding(0x7feffffffffffffe, bits, 1000, 1);
        rounding(1, bits, -1040, 1);
        rounding(0x000fffffffffffff, bits, -1040, 1);
    }
    return report("dd", 10 * n);
}
