// defect: i < 21 * n => i < 20 * n
// defect: asif_m64_div_limb(p, n, 9) => asif_m64_div_limb(p, n, 8)
// defect: 0xc9e3b39803f2f6af => 0xc9e3b39803f2f6ae
// defect: n, 5909) => n, 5910)
// defect: asif_m64_div_size(t, n, 6 * n - i) => asif_m64_div_size(t, n, 6 * n - i + 1)
// defect: i < 8; i++ => i < 7; i++
// defect: ze > (int)k - 2 ? 2 => ze > (int)k - 2 ? 80
// defect: kind > ASIF_M64_COSH) asif_m64_mul_limb => kind > ASIF_M64_TANH) asif_m64_mul_limb
// defect: kind > ASIF_M64_COSH) asif_m64_fixed_mul => kind > ASIF_M64_TANH) asif_m64_fixed_mul
// defect: 2 * k + 1 => 2 * k
// defect: asif_m64_dyadic(y, 1, k, n) => asif_m64_dyadic(y, 1, k + 1, n)
// defect: return side & 1 => return side >> 1
// undefined [global-buffer-overflow]: ASIF_M64_LN2, 8 - n => ASIF_M64_LN2, 9 - n
// undefined [arrays of limbs are not free]: asif_m64_free(p); => 
/* The exact slow path of expm1, sinh, cosh, tanh and their inverses: the errors that its proof
 * allows, and the side of the numbers with 25 to 64 bits that are closest to a value or far from it,
 * for every precision. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/hyper_side.h"

enum { LIMBS = 40 };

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

/* ln(2), the remainder and the two powers within the bounds of the proof. */
static void parts(asif_m64_size n) {
    uint64_t *r = asif_m64_limbs(n), *w = asif_m64_limbs(n);
    mpfr_t x, y, l;
    mpfr_inits2(64 * LIMBS + 200, x, y, l, (mpfr_ptr)0);
    uint64_t in[] = {n, 0, 0};
    mpfr_const_log2(l, MPFR_RNDN);
    note("ln 2", in, 1);
    asif_m64_ln_two(r, n);
    expect(near(r, n, l, 3), "ln 2", in, 1);
    asif_m64_ln_two_sum(r, n);
    expect(near(r, n, l, 3), "ln 2", in, 1);
    for (int i = 0; i < 40; i++) {
        for (asif_m64_size j = 0; j < n; j++) r[j] = rng();
        r[n - 1] = rng() >> (53 + rng() % 11);
        in[1] = r[n - 1];
        in[2] = r[n - 2];
        number(x, r, n);
        mpfr_div_2ui(x, x, 64 * (n - 1), MPFR_RNDN);
        note("the split", in, 3);
        uint32_t k = asif_m64_ln_split(r, n);
        mpfr_mul_ui(y, l, k, MPFR_RNDN);
        mpfr_sub(x, x, y, MPFR_RNDN);
        expect(mpfr_cmp_d(x, 0) >= 0 && mpfr_cmp_d(x, 0.9) < 0 && near(r, n, x, 3 * k + 1), "the split",
               in, 3);
        number(x, r, n);
        mpfr_div_2ui(x, x, 64 * (n - 1), MPFR_RNDN);
        note("the power", in, 3);
        asif_m64_exp_limbs(w, r, 0, n);
        mpfr_exp(y, x, MPFR_RNDN);
        expect(near(w, n, y, 0x1p13), "e^r", in, 3);
        asif_m64_exp_limbs(w, r, 1, n);
        mpfr_neg(x, x, MPFR_RNDN);
        mpfr_exp(y, x, MPFR_RNDN);
        expect(near(w, n, y, 0x1p13), "e^-r", in, 3);
    }
    mpfr_clears(x, y, l, (mpfr_ptr)0);
    asif_m64_free(r);
    asif_m64_free(w);
}

/* The function toward zero. */
static void value(mpfr_t v, uint32_t kind, mpfr_srcptr t) {
    if (kind == 0) mpfr_expm1(v, t, MPFR_RNDZ);
    if (kind == 1) {
        mpfr_t a;
        mpfr_init2(a, 64);
        mpfr_neg(a, t, MPFR_RNDN); /* Exact. */
        mpfr_expm1(v, a, MPFR_RNDZ);
        mpfr_neg(v, v, MPFR_RNDZ);
        mpfr_clear(a);
    }
    if (kind == 2) mpfr_sinh(v, t, MPFR_RNDZ);
    if (kind == 3) mpfr_cosh(v, t, MPFR_RNDZ);
    if (kind == 4) mpfr_tanh(v, t, MPFR_RNDZ);
}

/* Undecided pairs in the first round, for a t and a midpoint z of binary64. */
static unsigned long long rounds;

/* z = zm * 2^ze against the function, whose value toward zero is v. */
static void against(uint32_t kind, uint64_t m, uint32_t s, mpfr_srcptr v, uint64_t zm, int ze) {
    mpfr_t z;
    mpfr_init2(z, 64);
    mpfr_set_ui_2exp(z, zm, ze, MPFR_RNDN);
    int above = mpfr_cmp(v, z) >= 0;
    mpfr_clear(z);
    uint64_t in[] = {kind, m, s, zm, (uint32_t)ze, 0};
    expect(asif_m64_hyper_above(kind, m, s, zm, ze) == (uint32_t)above, "hyper", in, 5);
    for (asif_m64_size n = 2; n < 8; n++) {
        in[5] = n;
        note("hyper_side", in, 6);
        uint32_t side = asif_m64_hyper_side(kind, m, s, zm, ze, n);
        expect(side == 0 || side == (above ? 1u : 2u), "hyper_side", in, 6);
    }
}

/* t = m/2^s against numbers next to each function, and against numbers far away. */
static void one(uint64_t m, uint32_t s) {
    if (m == 0 || ldexp((double)m, -(int)s) >= 1023.9) return;
    int large = ldexp((double)m, -(int)s) > 8;
    mpfr_t t, v, y;
    mpfr_init2(t, 64);
    mpfr_init2(v, 500 + 3 * (long)s + (large ? 3100 : 0));
    mpfr_set_ui_2exp(t, m, -(long)s, MPFR_RNDN);
    for (uint32_t kind = 0; kind < 5; kind++) {
        value(v, kind, t);
        static const int BITS_OF_Z[] = {25, 54, 54, 64};
        mpfr_init2(y, BITS_OF_Z[rng() & 3]);
        mpfr_set(y, v, MPFR_RNDN);
        uint64_t r = rng();
        for (uint64_t i = 0; i < (r & 15) / 13; i++) {
            if (r >> 63) mpfr_nextabove(y);
            else mpfr_nextbelow(y);
        }
        int e = (int)mpfr_get_exp(y) - 64;
        mpfr_mul_2si(y, y, -e, MPFR_RNDN);
        uint64_t zm = mpfr_get_ui(y, MPFR_RNDZ);
        mpfr_clear(y);
        against(kind, m, s, v, zm, e);
        if (r & 0x700) continue;
        against(kind, m, s, v, zm, e + (int)(r >> 16 & 127) - 64);
        against(kind, m, s, v, rng() | 1ull << 63, (int)(r >> 32 & 4095) - 2048);
        if (r & 0x3800) continue;
        against(kind, m, s, v, zm, INT32_MAX - (int)(r >> 48 & 3));
    }
    mpfr_clears(t, v, (mpfr_ptr)0);
}

/* t = |x|, as a double and as a midpoint with its leading bit in the highest place. */
static void both(uint64_t word) {
    uint64_t u = word & 0x7fffffffffffffff;
    if (u >= 0x4090000000000000) return;
    uint32_t e = (uint32_t)(u >> 52);
    uint64_t m = u & 0xfffffffffffff;
    if (e != 0) m = m + 0x10000000000000;
    else e = 1;
    one(m, 1075 - e);
    m = 2 * m + 1;
    int z = __builtin_clzll(m);
    one(m << z, 1076 - e + (uint32_t)z);
}

/* How often the first size decides, for a double t and the closest midpoint to the value. */
static void first(uint32_t kind, uint64_t u) {
    uint64_t m = (u & 0xfffffffffffff) + 0x10000000000000;
    uint32_t s = 1075 - (uint32_t)(u >> 52);
    mpfr_t t, v, y;
    mpfr_init2(t, 53);
    mpfr_init2(v, 300);
    mpfr_init2(y, 53);
    mpfr_set_d(t, U2D(u), MPFR_RNDN);
    value(v, kind, t);
    mpfr_set(y, v, MPFR_RNDZ);
    int e = (int)mpfr_get_exp(y) - 64;
    mpfr_mul_2si(y, y, -e, MPFR_RNDN);
    uint64_t zm = mpfr_get_ui(y, MPFR_RNDZ) + 0x400;
    uint32_t low = e < 0 && (uint32_t)-e > s ? (uint32_t)-e : s;
    uint64_t in[] = {kind, m, s, zm, (uint32_t)e};
    note("first", in, 5);
    rounds += asif_m64_hyper_side(kind, m, s, zm, e, low / 64 + 4) == 0;
    mpfr_clears(t, v, y, (mpfr_ptr)0);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 1000);
    for (asif_m64_size i = 2; i <= LIMBS; i++) parts(i);
    for (size_t i = 0; i < COUNT(EDGES64); i++) both(EDGES64[i]);
    for (uint64_t e = 1; e < 1033; e += 37) both(e << 52);
    /* Next to the multiples of ln(2), where k changes, and next to 4096/5909 of an integer. */
    for (int i = 1; i < 1478; i += 7) {
        both(D2U(i * 0x1.62e42fefa39efp-1) + rng() % 3 - 1);
        both(D2U(i * 4096.0 / 5909) + rng() % 3 - 1);
    }
    for (unsigned long long i = 0; i < n; i++) {
        both(rng() % 0x4090000000000000);
        both(0x3c90000000000000 + rng() % 0x0400000000000000); /* From 2^-54 up. */
        both(0x3f50000000000000 + rng() % 0x0140000000000000);
        one(rng() >> (rng() & 63), 64 + (uint32_t)(rng() & 63));
        one(rng(), 54 + (uint32_t)(rng() & 15));
        for (uint32_t kind = 0; kind < 5; kind++) {
            first(kind, 0x3e40000000000000 + rng() % 0x0246000000000000); /* 2^-27 to 700. */
            if (kind < 2) first(kind, 0x3ca0000000000000 + rng() % 0x01a0000000000000);
        }
    }
    if (rounds) printf("hyper_side: %llu times the first size does not tell\n", rounds);
    return report("hyper_side", 20 * n) || rounds > n / 100;
}
