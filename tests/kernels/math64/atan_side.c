// defect: asif_m64_mul_limb(t, n, ym) => asif_m64_mul_limb(t, n, ym + 1)
// defect: asif_m64_shr(t, n, yk) => asif_m64_shr(t, n, yk + 1)
// defect: asif_m64_mul_limb(c, n, b) => asif_m64_mul_limb(c, n, a)
// defect: asif_m64_shr(c, n, kb) => asif_m64_shr(c, n, ka)
// defect: asif_m64_mul_limb(s, n, a) => asif_m64_mul_limb(s, n, b)
// defect: asif_m64_shr(s, n, ka) => asif_m64_shr(s, n, kb)
// defect: asif_m64_order(o, c, n) => asif_m64_order(c, o, n)
// defect: asif_m64_dyadic(o, b, kb, n) => asif_m64_dyadic(o, b, ka, n)
// defect: return side & 1 => return side >> 1
// defect [leak]: asif_m64_free(o); =>
// defect trig_side.h: if (left != 0) => if (left == 0)
// undefined [arrays of limbs are not free]: asif_m64_free(s); => 
// undefined [heap-use-after-free]: asif_m64_free(t); => asif_m64_free(t); asif_m64_shr(t, n, 1);
/* The exact slow path of atanpi and atan2: the side of the numbers with 25 to 62 bits that are
 * closest to a value, for arguments of 53 bits and every precision. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/atan_side.h"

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

/* The angle of (a/2^ka, b/2^kb), over pi with `turns`, or of (-a/2^ka, b/2^kb) with `left`. */
static void one(uint32_t turns, uint64_t b, uint32_t kb, uint64_t a, uint32_t ka, uint32_t left) {
    mpfr_t x, y, v;
    mpfr_inits2(64, x, y, (mpfr_ptr)0);
    mpfr_init2(v, 2400);
    mpfr_set_ui(y, b, MPFR_RNDN);
    mpfr_div_2ui(y, y, kb, MPFR_RNDN);
    mpfr_set_ui(x, a, MPFR_RNDN);
    mpfr_div_2ui(x, x, ka, MPFR_RNDN);
    if (left) mpfr_neg(x, x, MPFR_RNDN);
    if (turns) mpfr_atan2pi(v, y, x, MPFR_RNDZ);
    else mpfr_atan2(v, y, x, MPFR_RNDZ);
    uint64_t ym;
    uint32_t yk;
    int above = close_to(v, some_bits(), some_step(), &ym, &yk);
    double most = turns ? 0.5 : 3.14159265;
    if (ldexp((double)ym, -(int)yk) <= most) {
        uint64_t in[] = {b, kb, a, ka, ym, yk, left, 0};
        const char *name = turns ? "atanpi" : "atan2";
        note(name, in, 7);
        uint32_t got = turns ? asif_m64_atanpi_above(b, kb, a, ka, ym, yk)
                             : asif_m64_atan2_above(b, kb, a, ka, left, ym, yk);
        expect(got == (uint32_t)above, name, in, 7);
        for (asif_m64_size n = 2; n < 6; n++) {
            in[7] = n;
            note(name, in, 8);
            uint32_t side = turns ? asif_m64_atanpi_side(b, kb, a, ka, ym, yk, n)
                                  : asif_m64_atan2_side(b, kb, a, ka, left, ym, yk, n);
            expect(side == 0 || side == (above ? 1u : 2u), name, in, 8);
        }
    }
    mpfr_clears(x, y, v, (mpfr_ptr)0);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 5000);
    for (unsigned long long i = 0; i < n; i++) {
        uint64_t b = rng() >> 11 | 1ull << 52, a = rng() >> 11 | 1ull << 52, s = rng();
        uint32_t left = (uint32_t)(s >> 63), k = (uint32_t)(s % 64);
        one(0, b, 0, a, k, left);
        one(0, b, k, a, 0, left);
        one(1, b, 0, a, k, 0);
        one(1, b, k, a, 0, 0);
        one(1, b >> s % 50 | 1, 52, 1, 0, 0);
        one(1, b >> s % 50 | 1, 52, 3, 1, 0);
        if (i % 16 == 0) one(1, b, 52 + (uint32_t)(s % 1022), 1, 0, 0);
    }
    return report("atan_side", 20 * n);
}
