// defect: 57121, 5 * n => 57121, 3 * n
// defect: asif_m64_div_size(t, n, j + 2) => asif_m64_div_size(t, n, j + 3)
// defect: asif_m64_div_limb(c, n, 6) => asif_m64_div_limb(c, n, 5)
// defect: i = 1; i < n; i++) far => i = 0; i < n; i++) far
// defect: (asif_m64_size)(up / 64) + 1 => (asif_m64_size)(up / 128) + 1
// defect: q = q + 1 => q = q + 2
// defect: (q & 1) ^ => (q >> 1 & 1) ^
// defect: if (left != 0) => if (left == 0)
// defect: asif_m64_shr(c, n, kb) => asif_m64_shr(c, n, ka)
// defect: less == 0 ? 1 : 2 => less == 0 ? 2 : 1
// defect limbs.h: borrow = (uint64_t)(t >> 64) & 1 => borrow = (uint64_t)(t >> 64) & 0
/* The exact slow path of the trigonometric functions: the errors that its proof allows, and the
 * side of the numbers with 25 to 62 bits that are closest to a value, for every precision. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/trig_side.h"

enum { BITS = 700, LIMBS = 48 };

static void (expect)(int ok, const char *what, const uint64_t *in, int n) {
    tested++;
    if (ok) return;
    if (wrong++ < 10) {
        printf("%s:", what);
        for (int i = 0; i < n; i++) printf(" %llx", (unsigned long long)in[i]);
        printf("\n");
    }
}

/* This notes the input before it evaluates `ok`. */
#define expect(ok, ...) (note(__VA_ARGS__), (expect)(ok, __VA_ARGS__))

/* The number in n limbs, in units of the first limb. */
static void number(mpfr_t out, const uint64_t *a, asif_m64_size n) {
    mpz_t z;
    mpz_init(z);
    mpz_import(z, n, -1, 8, 0, 0, a);
    mpfr_set_z(out, z, MPFR_RNDN);
    mpz_clear(z);
}

/* Whether n limbs hold a number that is closer to `v` than `most` units. */
static int near(const uint64_t *a, asif_m64_size n, mpfr_srcptr v, double most) {
    mpfr_t x, y;
    mpfr_inits2(64 * LIMBS + 200, x, y, (mpfr_ptr)0);
    number(x, a, n);
    mpfr_mul_2ui(y, v, 64 * (n - 1), MPFR_RNDN);
    mpfr_sub(x, x, y, MPFR_RNDN);
    int ok = mpfr_cmpabs_ui(x, (unsigned long)most) < 0;
    mpfr_clears(x, y, (mpfr_ptr)0);
    return ok;
}

/* pi and both series within the bounds of the proof. */
static void series(asif_m64_size n) {
    uint64_t *t = asif_m64_limbs(n), *r = asif_m64_limbs(n);
    mpfr_t x, y;
    mpfr_inits2(64 * LIMBS + 200, x, y, (mpfr_ptr)0);
    uint64_t in[] = {n, 0, 0};
    note("pi", in, 1);
    asif_m64_pi(r, n);
    mpfr_const_pi(x, MPFR_RNDN);
    expect(near(r, n, x, 6), "pi", in, 1);
    for (int i = 0; i < 40; i++) {
        for (asif_m64_size j = 0; j < n; j++) t[j] = rng();
        t[n - 1] = rng() & 3;
        if (t[n - 1] == 3) t[n - 2] = t[n - 2] >> 3;
        if (i % 5 == 4) t[n - 1] = 0, t[n - 2] = t[n - 2] >> (rng() & 63);
        if (i == 0) t[n - 1] = 3, t[n - 2] = 0x243f6a8885a308d3; /* Just below pi. */
        in[1] = t[n - 1];
        in[2] = t[n - 2];
        number(x, t, n);
        mpfr_div_2ui(x, x, 64 * (n - 1), MPFR_RNDN);
        note("the series", in, 3);
        asif_m64_cos_rest(r, t, n);
        mpfr_cos(y, x, MPFR_RNDN);
        mpfr_ui_sub(y, 1, y, MPFR_RNDN);
        expect(near(r, n, y, 64), "1 - cos", in, 3);
        asif_m64_sin_rest(r, t, n);
        mpfr_sin(y, x, MPFR_RNDN);
        mpfr_sub(y, x, y, MPFR_RNDN);
        expect(near(r, n, y, 64), "t - sin", in, 3);
    }
    mpfr_clears(x, y, (mpfr_ptr)0);
    asif_m64_free(t);
    asif_m64_free(r);
}

/* A number with few bits next to `v` >= 0, as ym/2^yk, and whether `v` is above it. MPFR rounded
 * `v` toward zero from a number that is not one of these. */
static int close_to(mpfr_srcptr v, int bits, int away, uint64_t *ym, uint32_t *yk) {
    mpfr_t y;
    mpz_t z;
    mpfr_init2(y, bits);
    mpz_init(z);
    mpfr_set(y, v, MPFR_RNDN);
    for (; away > 0; away--) mpfr_nextabove(y);
    for (; away < 0; away++) mpfr_nextbelow(y);
    long e = mpfr_get_z_2exp(z, y);
    if (mpfr_sgn(y) <= 0) {
        mpz_set_ui(z, 0);
        e = 0;
    }
    if (e > 0) abort();
    *ym = mpz_get_ui(z);
    *yk = (uint32_t)-e;
    int above = mpfr_cmp(v, y) >= 0;
    mpfr_clear(y);
    mpz_clear(z);
    return above;
}

static int some_bits(void) {
    static const int BITS_OF_Y[] = {25, 54, 54, 62};
    return BITS_OF_Y[rng() & 3];
}
static int some_step(void) {
    uint64_t r = rng() & 15;
    return r == 0 ? 1 : r == 1 ? -1 : r == 2 ? 1000 : r == 3 ? -1000 : 0;
}

/* sin(pi r) and cos(pi r) for r = m/2^k <= 1. */
static void sinpi_one(uint64_t m, uint32_t k) {
    mpfr_t r, v;
    mpfr_inits2(BITS + 1200, r, v, (mpfr_ptr)0);
    for (uint32_t cosine = 0; cosine < 2; cosine++) {
        mpfr_const_pi(r, MPFR_RNDN);
        mpfr_mul_ui(r, r, m, MPFR_RNDN);
        mpfr_div_2ui(r, r, k, MPFR_RNDN);
        if (cosine) mpfr_cos(v, r, MPFR_RNDZ);
        else mpfr_sin(v, r, MPFR_RNDZ);
        uint64_t ym;
        uint32_t yk;
        int above = close_to(v, some_bits(), some_step(), &ym, &yk);
        uint64_t in[] = {cosine, m, k, ym, yk, 0};
        expect(asif_m64_sinpi_above(cosine, m, k, ym, yk) == (uint32_t)above, "sinpi", in, 5);
        for (asif_m64_size n = 2; n < 6; n++) {
            in[5] = n;
            note("sinpi_side", in, 6);
            uint32_t side = asif_m64_sinpi_side(cosine, m, k, ym, yk, n);
            expect(side == 0 || side == (above ? 1u : 2u), "sinpi_side", in, 6);
        }
    }
    mpfr_clears(r, v, (mpfr_ptr)0);
}

/* |sin(x)| and |cos(x)| for a finite x that is not zero. */
static void trig_one(uint64_t word) {
    uint64_t u = word & 0x7fffffffffffffff;
    if (u == 0 || u >= 0x7ff0000000000000) return;
    uint32_t e = (uint32_t)(u >> 52);
    uint64_t m = u & 0xfffffffffffff;
    if (e != 0) m = m + 0x10000000000000;
    else e = 1;
    uint32_t up = e > 1022 ? e - 1022 : 0, down = e > 1022 ? 0 : 1022 - e;
    mpfr_t x, v;
    mpfr_init2(x, 53);
    mpfr_init2(v, BITS + 1200);
    mpfr_set_d(x, U2D(u), MPFR_RNDN);
    /* The remainder, from the 1100 bits of x and pi, is within 5 units. */
    asif_m64_size n = 3;
    uint64_t *t = asif_m64_limbs(n);
    note("quarter", &word, 1);
    uint32_t q = asif_m64_quarter(t, m, up, down, n);
    mpfr_t p, w;
    mpfr_inits2(2600, p, w, (mpfr_ptr)0);
    mpfr_const_pi(p, MPFR_RNDN);
    mpfr_div_2ui(p, p, 1, MPFR_RNDN);
    mpfr_div(w, x, p, MPFR_RNDN);
    mpfr_floor(w, w);
    mpz_t z;
    mpz_init(z);
    mpfr_get_z(z, w, MPFR_RNDN);
    mpfr_mul(w, w, p, MPFR_RNDN);
    mpfr_sub(w, x, w, MPFR_RNDN);
    uint64_t in[] = {word, q, 0, 0, 0, 0};
    expect(q == mpz_fdiv_ui(z, 4) && near(t, n, w, 5), "quarter", in, 2);
    mpz_clear(z);
    mpfr_clears(p, w, (mpfr_ptr)0);
    asif_m64_free(t);
    for (uint32_t cosine = 0; cosine < 2; cosine++) {
        if (cosine) mpfr_cos(v, x, MPFR_RNDZ);
        else mpfr_sin(v, x, MPFR_RNDZ);
        mpfr_abs(v, v, MPFR_RNDZ);
        uint64_t ym;
        uint32_t yk;
        int above = close_to(v, some_bits(), some_step(), &ym, &yk);
        in[1] = cosine, in[2] = ym, in[3] = yk;
        note("trig", in, 4);
        uint32_t got = asif_m64_trig_above(cosine, m, up, down, ym, yk);
        expect(got == (uint32_t)above, "trig", in, 4);
        for (n = 2; n < 6; n++) {
            in[4] = n;
            note("trig_side", in, 5);
            uint32_t side = asif_m64_trig_side(cosine, m, up, down, ym, yk, n);
            expect(side == 0 || side == (above ? 1u : 2u), "trig_side", in, 5);
        }
    }
    mpfr_clears(x, v, (mpfr_ptr)0);
}

static void split(uint32_t u, uint64_t *m, uint32_t *e) {
    *m = u & 0x7fffff;
    *e = u >> 23;
    if (*e != 0) *m = *m + 0x800000;
    else *e = 1;
}

/* atan2(b, a) and atan2(b, -a) for positive b and a. */
static void atan2_one(uint32_t b, uint32_t a) {
    b &= 0x7fffffff, a &= 0x7fffffff;
    if (a == 0 || b == 0 || a >= 0x7f800000 || b >= 0x7f800000) return;
    uint64_t mb, ma;
    uint32_t eb, ea;
    split(b, &mb, &eb);
    split(a, &ma, &ea);
    uint32_t top = ea > eb ? ea : eb;
    mpfr_t x, y, v;
    mpfr_inits2(24, x, y, (mpfr_ptr)0);
    mpfr_init2(v, BITS);
    for (uint32_t left = 0; left < 2; left++) {
        mpfr_set_flt(y, U2F(b), MPFR_RNDN);
        mpfr_set_flt(x, left ? -U2F(a) : U2F(a), MPFR_RNDN);
        mpfr_atan2(v, y, x, MPFR_RNDZ);
        uint64_t ym;
        uint32_t yk;
        int bits = some_bits(), step = some_step();
        int above = close_to(v, bits, step, &ym, &yk);
        if (ldexp((double)ym, -(int)yk) > 3.14159265) continue; /* y must be below pi. */
        uint64_t in[] = {b, a, left, ym, yk, 0};
        note("atan2", in, 5);
        uint32_t got = asif_m64_atan2_above(mb, top - eb, ma, top - ea, left, ym, yk);
        expect(got == (uint32_t)above, "atan2", in, 5);
        for (asif_m64_size n = 2; n < 6; n++) {
            in[5] = n;
            note("atan2_side", in, 6);
            uint32_t side = asif_m64_atan2_side(mb, top - eb, ma, top - ea, left, ym, yk, n);
            expect(side == 0 || side == (above ? 1u : 2u), "atan2_side", in, 6);
        }
    }
    mpfr_clears(x, y, v, (mpfr_ptr)0);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 4000);
    for (asif_m64_size i = 2; i <= LIMBS; i++) series(i);
    /* Close to a multiple of pi/2, the closest one of binary64 among them. */
    static const uint64_t NEAR[] = {
        0x7506ac5b262ca1ff, 0x3ff921fb54442d18, 0x400921fb54442d18, 0x4012d97c7f3321d2,
        0x401921fb54442d18, 0x40f921fb54442d18, 0x41d921fb54442d18, 0x7fefffffffffffff,
    };
    for (size_t i = 0; i < COUNT(NEAR); i++) trig_one(NEAR[i]);
    for (size_t i = 0; i < COUNT(EDGES64); i++) trig_one(EDGES64[i]);
    for (size_t i = 0; i < COUNT(EDGES32); i++)
        for (size_t j = 0; j < COUNT(EDGES32); j++) atan2_one(EDGES32[i], EDGES32[j]);
    for (unsigned long long i = 0; i < n; i++) {
        uint64_t m = rng() >> 11 | 1;
        uint32_t k = 54 + (uint32_t)(rng() & 7);
        sinpi_one(m, k);
        sinpi_one((m & 0xffff) | 1, 17);
        if (i % 16 == 0) sinpi_one(m, 54 + (uint32_t)(rng() % 1020));
        trig_one(rng());
        trig_one(0x3fc0000000000000 + (rng() & 0x007fffffffffffff));
        uint32_t s = (uint32_t)rng();
        atan2_one((uint32_t)rng(), (uint32_t)rng());
        atan2_one(0x3f800000 + (s & 0x1ffffff), 0x3f800000 + ((uint32_t)rng() & 0x1ffffff));
        atan2_one(0x3f800000 + (s & 0xff0000), 0x3f000000 + ((uint32_t)rng() & 0x1ff0000));
    }
    return report("trig_side", 20 * n);
}
