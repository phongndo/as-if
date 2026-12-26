// defect: (low >> (2 * d)) => (low >> (2 * d + 1))
// defect: t.rest != 0 || => 
// defect: (y & 1) == 0 => (y & 1) == 1
// defect: && !asif_m64_hypot_above(t, r + 1) => 
// defect: b = 0x0020000000000000 => b = 0x0010000000000000
// defect: if (d > 26 => if (d > 25
// defect: (i + t.g) << 52 => i << 52
// defect: c < 0x7ff0000000000000 ? c => c < 0x7ff8000000000000 ? c
// defect: a == 0x7ff0000000000000 || => 
// defect [guesses]: (1074 + g) << 52 => (1073 + g) << 52
// undefined [shift exponent]: if (d > 26 || b == 0) => if (b == 0)
/* hypot: the root of MPFR on edges, random words, exact midpoints and sums close to one. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/hypot.h"

static mpfr_t p, q, r;
static unsigned long long ties, missed, guessed;

static void one(uint64_t a, uint64_t b) {
    double x = U2D(a), y = U2D(b), want;
    if (isinf(x) || isinf(y)) {
        want = INFINITY;
    } else if (isnan(x) || isnan(y)) {
        want = NAN;
    } else {
        mpfr_set_d(p, x, MPFR_RNDN);
        mpfr_set_d(q, y, MPFR_RNDN);
        int t = mpfr_hypot(r, p, q, MPFR_RNDZ);
        want = to_double(r, t);
        /* An exact result with 54 bits is a midpoint, unless it underflows. */
        ties += t == 0 && !mpfr_zero_p(r) && mpfr_min_prec(r) == 54;
    }
    compare64("hypot", D2U(as_if_hypot_cr(x, y)), D2U(want), (uint64_t[]){a, b}, 2);
}

/* The search, which the function rarely needs, and whether the guess was wrong, for m and n below
 * 2^53. */
static void inside(uint64_t m, uint64_t n, uint64_t d) {
    mpfr_set_d(p, (double)m, MPFR_RNDN);
    mpfr_set_d(q, ldexp((double)n, -(int)d), MPFR_RNDN);
    int t = mpfr_hypot(r, p, q, MPFR_RNDZ);
    asif_m64_radicand s = asif_m64_hypot_sum(m, n, d);
    mpfr_div_2ui(r, r, (unsigned long)s.g, MPFR_RNDZ);
    /* The nearest integer to the root, from the units of the subnormal numbers. */
    mpfr_div_2ui(r, r, 1074, MPFR_RNDZ);
    uint64_t want = D2U(to_double(r, t)), got = asif_m64_hypot_search(s);
    compare64("the search", got, want, (uint64_t[]){m, n, d}, 3);
    ++guessed;
    missed += asif_m64_hypot_guess(m, n, d, s.g) != want;
}

/* Both orders and random signs. */
static void both(uint64_t a, uint64_t b) {
    uint64_t s = rng();
    a |= (s & 1) << 63;
    b |= (s >> 1 & 1) << 63;
    if (s & 4) one(a, b);
    else one(b, a);
}

/* A tie of the integers a and b: a*a + b*b is the square of an odd number of 54 bits. */
static int triple(uint64_t *a, uint64_t *b) {
    uint64_t s = rng(), t = rng();
    uint64_t m = 2 + s % ((1ull << (2 + (t >> 32) % 25)) - 1), n = 1 + (s >> 32) % (m - 1);
    if (((m ^ n) & 1) == 0) return 0;
    uint64_t c = m * m + n * n;
    if (c >= 1ull << 54) return 0;
    uint64_t least = ((1ull << 53) + c - 1) / c, most = ((1ull << 54) - 1) / c;
    if (least > most) return 0;
    uint64_t k = (least + t % (most - least + 1)) | 1;
    if (k > most) return 0;
    *a = k * (m * m - n * n);
    *b = k * 2 * m * n;
    return 1;
}

/* m * 2^e, rounded if m has more than 53 bits. */
static uint64_t word(uint64_t m, int e) { return D2U(ldexp((double)m, e)); }

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 1000000);
    const uint64_t low = 0xfffffffffffff;
    mpfr_inits2(53, p, q, (mpfr_ptr)0);
    mpfr_init2(r, PRECISION);
    for (size_t i = 0; i < 2 * COUNT(EDGES64); i++)
        for (size_t j = 0; j < 2 * COUNT(EDGES64); j++)
            one(EDGES64[i / 2] | (uint64_t)(i & 1) << 63, EDGES64[j / 2] | (uint64_t)(j & 1) << 63);
    /* Every small distance of the exponents. Above 26 the result is the larger number. */
    for (uint64_t d = 0; d < 40; d++)
        for (int k = 0; k < 4000; k++) {
            uint64_t a = rng() & low, b = rng() & low;
            uint64_t e = k % 2 ? 40 + rng() % 2007 : d + rng() % 3;
            if (k % 8 == 0) a &= 7, b |= low - 7; /* The largest quotient for this distance. */
            both(a | e << 52, b | (e - d) << 52);
        }
    for (unsigned long long i = 0; i < n; i++)
        inside(1ull << 52 | rng() >> 12, 1ull << 52 | rng() >> 12, 1 + rng() % 26);
    /* A checked search can repair a poor guess. Finish all result comparisons. */
    int slow = check_guesses("hypot", missed, guessed, n / 1000);
    /* A significand that rounds up to 2^53, and one next to it. */
    for (uint64_t k = 0; k < 2000; k++) inside((1ull << 53) - 1, 94906265 - 1000 + k, 0);
    /* Subnormal results. */
    for (unsigned long long i = 0; i < n; i++) {
        uint64_t s = rng(), t = rng();
        inside((1ull << 52 | s >> 12) >> (t & 0x1f), (s & low) >> (t & 0x1f) >> 1 | 1, 0);
    }
    for (unsigned long long i = 0; i < n; i++) {
        uint64_t a = rng(), b = rng(), t = rng(), c = (t >> 40) % 5 - 2;
        one(a, b);
        /* Exponents that differ by at most 28. */
        both(a & ~0ull >> 1, ((a & ~0ull >> 1) - (b & 0x01bfffffffffffff)) & ~0ull >> 1);
        /* x*x + y*y next to (x + u/2)^2 for the last place u of x. */
        uint64_t m = 1ull << 52 | (a & low);
        int e = (int)(t >> 48) % 2045 - 1074;
        both(word(m, e), D2U(ldexp(sqrt((double)m + 0.25), e)) + c);
        /* The same for a smaller x. */
        uint64_t less = m - (b & 0xfffffff);
        double y = sqrt(((double)(m - less) + 0.5) * (double)(m + less));
        both(word(less, e), D2U(ldexp(y, e)) + c);
        /* Exact ties, down to subnormal arguments, and their neighbors. */
        uint64_t f, g;
        if (triple(&f, &g)) {
            both(word(f, e), word(g, e));
            both(word(f, e), word(g, e) + c);
            /* The search has to find them if the guess does not. */
            if (f < 1ull << 53 && g < 1ull << 53) inside(f < g ? g : f, f < g ? f : g, 0);
        }
        /* Subnormal arguments, and small ones. */
        both(a & low, b & low);
        both(a & 0x3ff, b & 0x3ff);
        both(a & 0x001fffffffffffff, b & 0x001fffffffffffff);
        /* The border of overflow. */
        both(0x7fe0000000000000 | (a & low), 0x7fc0000000000000 + (b & 0x002fffffffffffff));
        y = sqrt((0x1p53 - 0.5 - (double)m) * (0x1p53 - 0.5 + (double)m));
        both(word(m, 971), D2U(ldexp(y, 971)) + c);
    }
    mpfr_clears(p, q, r, (mpfr_ptr)0);
    if (ties < n / 100) {
        printf("hypot: only %llu ties\n", ties);
        return 1;
    }
    return report("hypot", n) || slow;
}
