// defect: -0x1.1111111111111p-4 => 0x1.1111111111111p-4
// defect: 0x1.1b6e192ebbe44p+1 => 0x1.1b6e192ebbe64p+1
// defect: 5.0 * d < m => 6.0 * d < m
// defect: : v - u) => : u - v)
// defect: d < 0x1p-25 => d < 0x1p-15
// defect: asif_m64_d2u(v / u) - 1 => asif_m64_d2u(v / u) - 0
// defect: d * 0x1.0000000000008p+0 => d * 1.0
// defect: v, top - i, u => v, top - j, u
// defect: 0x800000) + 1 => 0x800000) + 0
// defect: left) | sign => left) | 0
// defect: 0x4016cbe4 => 0x4016cbe5
// modes [no result within 10 seconds]: if (c >= 0x40490fdb) return c; =>
/* atan2f: the angle of MPFR on edges, random words, every pair of exponents, fractions close to the
 * tangent of a midpoint, quotients close to a midpoint and exact midpoints. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/atan2f.h"

static mpfr_t p, q, r;
static unsigned long long slow;

static void one(uint32_t b, uint32_t a) {
    float y = U2F(b), x = U2F(a), want;
    if (isnan(x) || isnan(y)) {
        want = NAN;
    } else {
        mpfr_set_flt(p, y, MPFR_RNDN);
        mpfr_set_flt(q, x, MPFR_RNDN);
        int t = mpfr_atan2(r, p, q, MPFR_RNDZ);
        want = to_float(r, t);
        if (isfinite(x) && isfinite(y) && x != 0 && y != 0) {
            double d = asif_m64_atan2_fast(fabs((double)y), fabs((double)x), x < 0);
            uint64_t bits = D2U(d) & 0x1fffffff;
            slow += d >= 0x1p-25 && bits > 0x0ffffff8 && bits < 0x10000008;
            /* The exact step must return for a wrong c, which another rounding mode can give. */
            if (tested % 64 == 0) {
                uint32_t c = (uint32_t)rng() >> 1;
                note32("atan2_slow", (uint32_t[]){b, a, c}, 3);
                uint32_t v = asif_m64_atan2_slow(fabs((double)y), fabs((double)x), x < 0, c) - c;
                compare32("atan2_slow", v & ~1u, 0, (uint32_t[]){b, a, c}, 3);
            }
        }
    }
    compare32("atan2f", F2U(as_if_atan2f_cr(y, x)), F2U(want), (uint32_t[]){b, a}, 2);
}

/* m * 2^e as a word, for a float. */
static uint32_t word(uint32_t m, int e) { return F2U(ldexpf((float)m, e)); }

/* The last fraction n/d of the continued fraction of v/2^100 < 1 with n and d below 2^24. */
static void fraction(unsigned __int128 v, uint32_t *n, uint32_t *d) {
    unsigned __int128 a = (unsigned __int128)1 << 100, b = v;
    uint64_t n0 = 1, n1 = 0, d0 = 0, d1 = 1;
    while (b != 0) {
        unsigned __int128 k = a / b, c = a % b;
        if (k * d1 + d0 >= 1u << 24) break;
        uint64_t n2 = (uint64_t)k * n1 + n0, d2 = (uint64_t)k * d1 + d0;
        n0 = n1, n1 = n2, d0 = d1, d1 = d2;
        a = b, b = c;
    }
    *n = (uint32_t)n1;
    *d = (uint32_t)d1;
}

/* Arguments with an angle next to the midpoint after the code `c`, in every direction. */
static void near(uint32_t c, uint64_t s) {
    mpfr_set_d(r, ((double)U2F(c) + (double)U2F(c + 1)) / 2, MPFR_RNDN);
    mpfr_tan(r, r, MPFR_RNDN);
    int left = mpfr_sgn(r) < 0;
    mpfr_abs(r, r, MPFR_RNDN);
    int steep = mpfr_cmp_ui(r, 1) > 0;
    if (steep) mpfr_ui_div(r, 1, r, MPFR_RNDN);
    /* Move a small tangent up to the 100 bits. */
    int e = (int)mpfr_get_exp(r);
    mpfr_mul_2si(r, r, 100 - e, MPFR_RNDN);
    mpz_t z;
    mpz_init(z);
    mpfr_get_z(z, r, MPFR_RNDD);
    uint64_t w[2] = {0, 0};
    mpz_export(w, NULL, -1, 8, 0, 0, z);
    mpz_clear(z);
    uint32_t n, d;
    fraction((unsigned __int128)w[1] << 64 | w[0], &n, &d);
    int k = (int)(s & 0xff) % 200 - 100, l = k + e;
    if (n == 0 || k > 100 || l < -140) return;
    uint32_t u = word(n, l), v = word(d, k);
    uint32_t sign = (uint32_t)(s >> 8 & 1) << 31, other = (uint32_t)left << 31;
    if (steep) one(v | sign, u | other);
    else one(u | sign, v | other);
    /* A neighbor. */
    u += (uint32_t)(s >> 9 & 1) * 2 - 1;
    if (steep) one(v | sign, u | other);
    else one(u | sign, v | other);
}

/* The inverse of an odd number modulo 2^32. */
static uint32_t inverse(uint32_t m) {
    uint32_t v = m;
    for (int i = 0; i < 5; i++) v *= 2 - m * v;
    return v;
}

/* A quotient y/x = (m - j/x) / 2^24 for an odd m of 25 bits, which stands for a midpoint. */
static void quotient(uint32_t m, int j, int e, int f) {
    uint32_t x = (uint32_t)j * inverse(m) & 0xffffff;
    int64_t t = (int64_t)m * x - j;
    if (x == 0 || t <= 0 || t >> 48 != 0) return;
    one(word((uint32_t)(t >> 24), e), word(x, f));
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 500000);
    mpfr_inits2(24, p, q, (mpfr_ptr)0);
    mpfr_init2(r, PRECISION);
    for (size_t i = 0; i < 2 * COUNT(EDGES32); i++)
        for (size_t j = 0; j < 2 * COUNT(EDGES32); j++)
            one(EDGES32[i / 2] | (uint32_t)(i & 1) << 31, EDGES32[j / 2] | (uint32_t)(j & 1) << 31);
    for (uint32_t i = 0; i < 255; i++)
        for (uint32_t j = 0; j < 255; j++) {
            uint64_t s = rng();
            one((uint32_t)(s & 0x807fffff) | i << 23, (uint32_t)(s >> 32 & 0x807fffff) | j << 23);
        }
    for (unsigned long long i = 0; i < n; i++) {
        uint64_t s = rng(), t = rng();
        uint32_t a = (uint32_t)s, b = (uint32_t)(s >> 32), sign = (uint32_t)t & 0x80000000;
        one(a, b);
        /* Exponents that differ by at most 3. */
        one((a & 0x01ffffff) + 0x3f000000, ((b & 0x01ffffff) + 0x3f000000) | sign);
        /* Next to the borders 1/8, 3/8, 5/8 and 7/8 of the table. */
        uint32_t d = 1u << 20 | (a & 0xfffff), k = 2 * (b & 3) + 1;
        one(word(d * k, 0) + (uint32_t)(t & 3) - 1, word(8 * d, 0) | sign);
        /* Midpoints up to pi, half of them above 1/4. */
        near((t & 0x100 ? 0x3e800000 : 0x32000000) + (uint32_t)(t >> 32) %
             (t & 0x100 ? 0x01c90fda : 0x0e490fda), s);
        /* Quotients from 2^-126 up. */
        uint32_t m = 1u << 24 | (a & 0xffffff) | 1;
        int e = (int)(t >> 40 & 0xff) % 100 - 20, f = e + (int)(t >> 48 & 0xff) % 26;
        quotient(m, 1, e, f);
        quotient(m, -1, e, f);
        quotient(m, (int)(b & 15) - 8, e - 60, f + 40);
        /* Subnormal results: midpoints, numbers of the format and the neighbors of both. */
        int bits = 1 + (int)((t >> 32) % 23);
        uint32_t g = 1 + (a >> 8) % (1u << bits), h = 1 + (b >> 8) % (1u << (24 - bits));
        e = (int)(t >> 56) % 100 - 149;
        uint32_t c = (uint32_t)(t >> 40) % 3 - 1;
        one(word(g * h, e) | sign, word(h, e + 150));
        one((word(g * h, e) + c) | sign, word(h, e + 150));
        one(a & 0x807fffff, (b & 0x7fffff) + 0x7e800000);
    }
    mpfr_clears(p, q, r, (mpfr_ptr)0);
    printf("atan2f: %llu inputs for the slow path\n", slow);
    return report("atan2f", n) || slow < n / 4;
}
