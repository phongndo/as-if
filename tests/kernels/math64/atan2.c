// defect: << 66) - 1) / d => << 66)) / d
// defect: (v, k - 66) => (v, k - 65)
// defect: k > 60 => k > 50
// defect: k < -61 => k < -20
// defect: left != 0 ? 0x4002d97c7f3321d2 => left == 0 ? 0x4002d97c7f3321d2
// defect: 0x3fe921fb54442d18; => 0x3fe921fb54442d19;
// defect: ? 0x400921fb54442d18 : 0; => ? 0x400921fb54442d18 : 1;
// defect: , left) | sign => , left)
// defect: c | sign => c
// defect: return x + y => return 0.0
// defect: k + 1022 => k + 1023
// defect: (int)n.e - (int)d.e => (int)n.e - (int)d.e + 1
// defect: {u, 0.0}, left) => {u, 0.0}, 0)
// defect atan_near.h: return c + side => return c + (side | 1)
// defect atan_near.h: return c + side => return c + (side & 0)
// defect atan_near.h: left, z.m >> 10 => left & 0, z.m >> 10
// defect atan_core.h: x.hi < y.hi => 2.0 * x.hi < y.hi
// undefined [passing zero to __builtin_clz()]:  || a - 1 >= 0x7fefffffffffffff => 
/* atan2: the angle of MPFR on edges, random words, every pair of exponents, fractions close to the
 * tangent of a midpoint, quotients close to a midpoint and exact midpoints. */
#include "tests/kernels/math64/trig.h"
#include "kernels/math64/atan2.h"

static mpfr_t p, q, r;

static void one(uint64_t b, uint64_t a) {
    double y = U2D(b), x = U2D(a), want = NAN;
    uint64_t in[] = {b, a};
    if (!isnan(x) && !isnan(y)) {
        mpfr_set_d(p, y, MPFR_RNDN);
        mpfr_set_d(q, x, MPFR_RNDN);
        int t = mpfr_atan2(r, p, q, MPFR_RNDZ);
        want = to_double(r, t);
    }
    compare64("atan2", D2U(as_if_atan2_cr(y, x)), D2U(want), in, 2);
}

/* m * 2^e as a word. */
static uint64_t scaled(uint64_t m, int e) { return D2U(ldexp((double)m, e)); }

/* The parts, for the point (d, m * 2^k), or (-d, m * 2^k) with `left`. */
static void inside(uint64_t m, uint64_t d, int k, uint32_t left, int near) {
    uint64_t in[] = {m, d, (uint64_t)k, left};
    mpfr_t s, t;
    mpfr_inits2(300, s, t, (mpfr_ptr)0);
    mpfr_set_ui(s, m, MPFR_RNDN);
    mpfr_mul_2si(s, s, k, MPFR_RNDN);
    mpfr_set_ui(t, d, MPFR_RNDN);
    if (left) mpfr_neg(t, t, MPFR_RNDN);
    mpfr_atan2(s, s, t, MPFR_RNDZ);
    double z = mpfr_get_d(s, MPFR_RNDZ);
    asif_m64_dd v = {ldexp((double)m, k - 52), 0.0}, u = {ldexp((double)d, -52), 0.0};
    note("the core of atan2", in, 4);
    asif_m64_dd a = asif_m64_atan_core(v, u, left);
    mpfr_set_d(t, a.hi, MPFR_RNDN);
    mpfr_add_d(t, t, a.lo, MPFR_RNDN);
    mpfr_sub(t, t, s, MPFR_RNDN);
    mpfr_div(t, t, s, MPFR_RNDN);
    (part)(fabs(mpfr_get_d(t, MPFR_RNDA)) <= exp2(-67.6), "the core", z);
    (part)(fabs(a.lo) <= a.hi * 0x1p-49, "the size of the low word", z);
    asked++;
    unsure += asif_m64_dd_near(a, 67).sure == 0;
    if (near) {
        double want = mpfr_get_d(s, MPFR_RNDN);
        note("the exact step of atan2", in, 4);
        (part)(asif_m64_atan2_near(m, d, k, left, D2U(z)) == D2U(want), "the exact step", z);
    }
    mpfr_clears(s, t, (mpfr_ptr)0);
}

/* The last fraction n/d of the continued fraction of v < 1 with n and d below 2^53. */
static void ratio(mpfr_srcptr v, uint64_t *n, uint64_t *d) {
    mpz_t a, b, c, n0, n1, d0, d1;
    mpz_inits(a, b, c, n0, n1, d0, d1, (mpz_ptr)0);
    mpz_setbit(a, 260);
    mpfr_t s;
    mpfr_init2(s, 320);
    mpfr_mul_2si(s, v, 260, MPFR_RNDN);
    mpfr_get_z(b, s, MPFR_RNDD);
    mpfr_clear(s);
    mpz_set_ui(n0, 1);
    mpz_set_ui(d1, 1);
    while (mpz_sgn(b) != 0) {
        mpz_fdiv_qr(c, a, a, b);
        mpz_addmul(d0, c, d1);
        mpz_addmul(n0, c, n1);
        if (mpz_sizeinbase(d0, 2) > 53) break;
        mpz_swap(n0, n1);
        mpz_swap(d0, d1);
        mpz_swap(a, b);
    }
    *n = mpz_get_ui(n1);
    *d = mpz_get_ui(d1);
    mpz_clears(a, b, c, n0, n1, d0, d1, (mpz_ptr)0);
}

/* Arguments with an angle next to the midpoint after the code `c`, in every direction. */
static void next_to(uint64_t c, uint64_t s) {
    mpfr_t v;
    mpfr_init2(v, 300);
    mpfr_set_d(v, U2D(c), MPFR_RNDN);
    mpfr_add_d(v, v, U2D(c + 1), MPFR_RNDN);
    mpfr_div_2ui(v, v, 1, MPFR_RNDN);
    mpfr_tan(v, v, MPFR_RNDN);
    uint64_t left = (uint64_t)(mpfr_sgn(v) < 0) << 63, sign = s << 63;
    mpfr_abs(v, v, MPFR_RNDN);
    int steep = mpfr_cmp_ui(v, 1) > 0;
    if (steep) mpfr_ui_div(v, 1, v, MPFR_RNDN);
    /* Move a small tangent up, so that the fraction has all its bits. */
    int e = (int)mpfr_get_exp(v);
    mpfr_mul_2si(v, v, -e, MPFR_RNDN);
    uint64_t n, d;
    ratio(v, &n, &d);
    mpfr_clear(v);
    int k = (int)(s >> 32) % 900 - 450;
    uint64_t a = scaled(n, k + e), b = scaled(d, k);
    for (int i = 0; i < 2; i++) {
        if (steep) one(b | sign, a | left);
        else one(a | sign, b | left);
        a += (s >> 9 & 1) * 2 - 1; /* A neighbor. */
    }
}

/* The inverse of an odd number modulo 2^64. */
static uint64_t inverse(uint64_t m) {
    uint64_t v = m;
    for (int i = 0; i < 6; i++) v *= 2 - m * v;
    return v;
}

/* A quotient y/x = (m - j/x) / 2^53 for an odd m of 54 bits, which stands for a midpoint. */
static void quotient(uint64_t m, int64_t j, int e, int f) {
    uint64_t x = (uint64_t)j * inverse(m) & 0x1fffffffffffff;
    __int128 t = (__int128)m * x - j;
    if (x == 0 || t <= 0 || t >> 106 != 0) return;
    one(scaled((uint64_t)(t >> 53), e), scaled(x, f));
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 200000);
    mpfr_inits2(53, p, q, (mpfr_ptr)0);
    mpfr_init2(r, PRECISION);
    for (size_t i = 0; i < 2 * COUNT(EDGES64); i++)
        for (size_t j = 0; j < 2 * COUNT(EDGES64); j++)
            one(EDGES64[i / 2] | (uint64_t)i << 63, EDGES64[j / 2] | (uint64_t)j << 63);
    for (uint64_t i = 0; i < 2047; i += 1 + rng() % 7)
        for (uint64_t j = 0; j < 2047; j += 1 + rng() % 7)
            one((rng() & 0x800fffffffffffff) | i << 52, (rng() & 0x800fffffffffffff) | j << 52);
    for (unsigned long long i = 0; i < n; i++) {
        uint64_t s = rng(), t = rng(), a = rng(), b = rng(), sign = t & 1ull << 63;
        one(a, b);
        /* Exponents that differ by at most 3, and by at most 70. */
        one((a & 0x003fffffffffffff) + 0x3fe0000000000000,
            ((b & 0x003fffffffffffff) + 0x3fe0000000000000) | sign);
        one((a & 0x800fffffffffffff) | (1000 + s % 70) << 52,
            (b & 0x800fffffffffffff) | (1000 + (s >> 32) % 70) << 52);
        /* Next to the table numbers and the borders between them. */
        uint64_t d = 1ull << 44 | (a >> 20), k = 1 + (b & 255);
        one(scaled(d * k, 0) + (t & 3) - 1, scaled(256 * d, 0) | sign);
        one(scaled(256 * d, 0) | sign, (scaled(d * k, 0) + (t & 3) - 1) | (t << 40 & 1ull << 63));
        uint64_t m = 1ull << 52 | a >> 12, c = 1ull << 52 | b >> 12;
        inside(m, c, (int)(s % 122) - 61, (uint32_t)(t & 1), i % 16 == 0);
        inside(m, c, (int)(s >> 32) % 4 - 2, (uint32_t)(t & 1), 0);
        /* Midpoints up to pi: of any size, at least 1/4, and just below pi. */
        next_to(t % 0x400921fb54442d18, s);
        next_to(0x3fd0000000000000 + t % 0x003921fb54442d18, s);
        next_to(0x400921fb54442d18 - 1 - (t >> 14 >> s % 50), s);
        /* Quotients from 2^-1022 up. */
        m = 1ull << 53 | (a >> 11) | 1;
        int e = (int)(t >> 40) % 900 - 300, f = e + (int)((t >> 32 & 0xff) % 62);
        quotient(m, 1, e, f);
        quotient(m, -1, e, f);
        quotient(m, (int64_t)(b & 15) - 8, e - 500, f + 200);
        quotient(m, (int64_t)(b & 15) - 8, e, e + (int)((t >> 32 & 0xff) % 6));
        /* Subnormal results: midpoints, numbers of the format and the neighbors of both. */
        int bits = 1 + (int)((t >> 32) % 52);
        uint64_t g = 1 + (a >> 12) % (1ull << bits), h = 1 + (b >> 12) % (1ull << (53 - bits));
        e = (int)(t >> 50) % 900 - 1074;
        c = (t >> 40) % 3 - 1;
        one(scaled(g * h, e) | sign, scaled(h, e + 1075));
        one((scaled(g * h, e) + c) | sign, scaled(h, e + 1075));
        one(a & 0x800fffffffffffff, (b & 0xfffffffffffff) + 0x7fd0000000000000);
    }
    mpfr_clears(p, q, r, (mpfr_ptr)0);
    return report("atan2", 20 * n) | !rare("atan2");
}
