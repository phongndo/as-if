// defect: if (flip != 0) => if (flip == 0)
// defect: asif_m64_shr(a, n, 10) => asif_m64_shr(a, n, 9)
// defect: asif_m64_shr(d, n, k) => asif_m64_shr(d, n, k + 1)
// defect: asif_m64_add(a, d, n) => asif_m64_sub(a, d, n)
// defect: q & 1 => q >> 1
// defect: asif_m64_mul_limb(t, n, m) => asif_m64_mul_limb(t, n, m - 1)
// defect trig_side.h: i = 1; i < n; i++) far => i = 0; i < n; i++) far
// defect trig_side.h: (asif_m64_size)(up / 64) + 1 => (asif_m64_size)(up / 128) + 1
/* The exact slow path of the tangent: the side of the numbers with 25 to 54 bits that are closest
 * to a value below 2^64, for every precision. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/tan_side.h"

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

/* A number y = 2^10 * ym/2^k with few bits next to v >= 0, and whether v is above it. MPFR rounded
 * v toward zero from a number that is not one of these. */
static int close_to(mpfr_srcptr v, uint64_t *ym, uint32_t *k) {
    static const int BITS[] = {25, 52, 54, 54}, STEPS[] = {0, 0, 0, 0, 0, 1, -1, 1000, -1000};
    int bits = BITS[rng() & 3], away = STEPS[rng() % COUNT(STEPS)];
    mpfr_t y;
    mpz_t z;
    mpfr_init2(y, bits);
    mpz_init(z);
    mpfr_set(y, v, MPFR_RNDN);
    for (; away > 0; away--) mpfr_nextabove(y);
    for (; away < 0; away++) mpfr_nextbelow(y);
    long e = mpfr_get_z_2exp(z, y);
    *ym = mpz_get_ui(z);
    /* A number up to 2^64 with 54 bits is a multiple of 2^10, and one with fewer bits has room. */
    for (; e > 10; e--) *ym = *ym * 2;
    *k = (uint32_t)(10 - e);
    int above = mpfr_cmp(v, y) >= 0;
    mpfr_clear(y);
    mpz_clear(z);
    return above;
}

/* tan(pi r) for r = m/2^s < 1/2. */
static void tanpi_one(uint64_t m, uint32_t s) {
    mpfr_t r, v;
    mpfr_init2(r, 64);
    mpfr_init2(v, 1000);
    mpfr_set_ui_2exp(r, m, -(long)s, MPFR_RNDN);
    mpfr_tanpi(v, r, MPFR_RNDZ);
    uint64_t ym;
    uint32_t k;
    int above = close_to(v, &ym, &k);
    uint64_t in[] = {m, s, ym, k, 0};
    expect(asif_m64_tanpi_above(m, s, ym, k) == (uint32_t)above, "tanpi", in, 4);
    for (asif_m64_size n = 2; n < 6; n++) {
        in[4] = n;
        note("tanpi_side", in, 5);
        uint32_t side = asif_m64_tanpi_side(m, s, ym, k, n);
        expect(side == 0 || side == (above ? 1u : 2u), "tanpi_side", in, 5);
    }
    mpfr_clears(r, v, (mpfr_ptr)0);
}

/* |tan(x)| for a finite x that is not zero. */
static void tan_one(uint64_t word) {
    uint64_t u = word & 0x7fffffffffffffff;
    if (u == 0 || u >= 0x7ff0000000000000) return;
    uint32_t e = (uint32_t)(u >> 52);
    uint64_t m = u & 0xfffffffffffff;
    if (e != 0) m = m + 0x10000000000000;
    else e = 1;
    uint32_t up = e > 1022 ? e - 1022 : 0, down = e > 1022 ? 0 : 1022 - e;
    mpfr_t x, v;
    mpfr_init2(x, 53);
    mpfr_init2(v, 1000);
    mpfr_set_d(x, U2D(u), MPFR_RNDN);
    mpfr_tan(v, x, MPFR_RNDZ);
    mpfr_abs(v, v, MPFR_RNDZ);
    uint64_t ym;
    uint32_t k;
    int above = close_to(v, &ym, &k);
    uint64_t in[] = {word, ym, k, 0};
    expect(asif_m64_tan_above(m, up, down, ym, k) == (uint32_t)above, "tan", in, 3);
    for (asif_m64_size n = 2; n < 6; n++) {
        in[3] = n;
        note("tan_side", in, 4);
        uint32_t side = asif_m64_tan_side(m, up, down, ym, k, n);
        expect(side == 0 || side == (above ? 1u : 2u), "tan_side", in, 4);
    }
    mpfr_clears(x, v, (mpfr_ptr)0);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 8000);
    /* Close to a multiple of pi/2, the closest one of binary64 among them, and of pi/4. */
    static const uint64_t NEAR[] = {
        0x7506ac5b262ca1ff, 0x3ff921fb54442d18, 0x400921fb54442d18, 0x4012d97c7f3321d2,
        0x401921fb54442d18, 0x40f921fb54442d18, 0x41d921fb54442d18, 0x3fe921fb54442d18,
        0x4002d97c7f3321d2, 0x7fefffffffffffff,
    };
    for (int i = 0; i < 20; i++)
        for (size_t j = 0; j < COUNT(NEAR); j++) tan_one(NEAR[j]);
    for (size_t i = 0; i < COUNT(EDGES64); i++) tan_one(EDGES64[i]);
    /* Small tangents against 0: with too few limbs at the start, the search doubles them. */
    for (uint32_t s = 3; s <= 1074; s++) {
        uint64_t in[] = {3, s, 0, 0};
        expect(asif_m64_tanpi_above(3, s, 0, 0) == 1, "tanpi", in, 4);
        expect(asif_m64_tan_above(3, 0, s, 0, 0) == 1, "tan", in, 4);
    }
    for (unsigned long long i = 0; i < n; i++) {
        uint64_t m = rng() >> 11 | 1;
        tanpi_one(m, 54 + (uint32_t)(rng() & 7));
        tanpi_one((1ull << 53) - 1 - (rng() >> 11 >> rng() % 53), 54); /* Next to 1/2. */
        tanpi_one((m & 0xffff) | 1, 17);
        if (i % 16 == 0) tanpi_one(m, 54 + (uint32_t)(rng() % 1020));
        tan_one(rng());
        tan_one(0x3fc0000000000000 + (rng() & 0x007fffffffffffff));
    }
    return report("tan_side", 20 * n);
}
