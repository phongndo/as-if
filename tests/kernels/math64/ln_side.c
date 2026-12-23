// defect: 21 * (n - 2) => 18 * (n - 2)
// defect: 16 * (n - 2) / 3 + 1 => 4 * (n - 2) + 1
// defect: asif_m64_div_size(u, n, 2 * j + 1) => asif_m64_div_size(u, n, 2 * j + 2)
// defect: 0xc9e3b39803f2f6af => 0xc9e3b39803f2f6ae
// defect: ez >= 0 ? 1 : 0 => ez > 0 ? 0 : 1
// defect: eb < 0 ? (minus == 0 ? 1 : 0) : minus => minus
// defect: asif_m64_shr(u, n, s) => asif_m64_shr(u, n, s & 63)
// defect: high |= pos[i] ^ same => high |= pos[i] ^ (same & 1)
// defect: high == 0 ? 0 : 1 + below => high == 1 ? 0 : 1 + below
// defect limbs.h: b == 0 ? low => b == 1 ? low
// undefined limbs.h [shift exponent 64 is too large]: b == 0 ? low : low => low
// undefined limbs.h [heap-buffer-overflow]: i + q + 1 < n => i + q + 1 <= n
// undefined limbs.h [heap-buffer-overflow]: r[i + n] = carry => r[i + n + 1] = carry
// undefined limbs.h [uninitialized]: uint64_t rest = 0; => uint64_t rest;
// undefined base.h [differ]: calloc(n, sizeof *p) => malloc(n * sizeof *p)
// undefined [heap-use-after-free]: asif_m64_shr(u, n, s); => asif_m64_free(u); asif_m64_shr(u, n, s);
// undefined [arrays of limbs are not free]: asif_m64_free(w); => 
/* The side of a power: the sign of y*ln(b) - ln(z) against MPFR with 700 bits more than y has.
 * The numbers are random or next to equality. The logarithms are also compared as fixed-point
 * numbers. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/ln_side.h"

_Static_assert(sizeof(long) == 8, "MPFR takes 64-bit words as unsigned long");

typedef struct {
    uint64_t y, mb, mz;
    int eb, ez;
    uint32_t minus, s;
} Case;

static mpfr_t lnz, lnb, yv, left, unit;

static void set_word(mpfr_t r, uint64_t m, long e) {
    mpfr_set_ui_2exp(r, m, e, MPFR_RNDN); /* Exact. */
}

static void set_log(mpfr_t r, uint64_t m, int e) {
    set_word(r, m, (long)e - 57);
    mpfr_log(r, r, MPFR_RNDN);
}

static void set_y(const Case *c) {
    set_word(yv, c->y, -(long)c->s);
    if (c->minus) mpfr_neg(yv, yv, MPFR_RNDN);
}

static void precision(long bits) {
    mpfr_set_prec(lnz, bits);
    mpfr_set_prec(lnb, bits);
    mpfr_set_prec(yv, bits);
    mpfr_set_prec(left, bits);
}

/* 1 above, 2 below, 0 if the numbers are equal to 600 bits more than y has. */
static int side(const Case *c) {
    precision(700 + (long)c->s);
    set_log(lnz, c->mz, c->ez);
    if (c->mb) set_log(lnb, c->mb, c->eb);
    else mpfr_set_ui(lnb, 1, MPFR_RNDN);
    set_y(c);
    mpfr_mul(left, yv, lnb, MPFR_RNDN);
    mpfr_sub(left, left, lnz, MPFR_RNDN);
    if (mpfr_zero_p(left) || mpfr_get_exp(left) < -600 - (long)c->s) return 0;
    return mpfr_sgn(left) > 0 ? 1 : 2;
}

/* Every size that the loop can reach, and those between. */
static void tries(Case c, int want) {
    for (size_t n = 7; n < 40; n += 1 + rng() % 9) {
        uint64_t in[] = {c.minus, c.y, c.s, c.mb, (uint32_t)c.eb, c.mz, (uint32_t)c.ez, n};
        note("ln_try", in, 8);
        uint64_t got = asif_m64_ln_try(c.minus, c.y, c.s, c.mb, c.eb, c.mz, c.ez, n);
        /* It must decide from two units of the margin. */
        int far = want && mpfr_get_exp(left) > 64 * (long)(n / 3) - 64 * (long)(n - 2) + 1;
        compare64("ln_try", got == 0 && !far ? (uint64_t)want : got, (uint64_t)want, in, 8);
    }
}

static void one(Case c) {
    uint64_t in[] = {c.minus, c.y, c.s, c.mb, (uint32_t)c.eb, c.mz, (uint32_t)c.ez};
    int want = side(&c);
    if (want == 0 || rng() % 64 == 0) tries(c, want);
    if (want == 0) return; /* The program does not end for equal numbers. */
    note("ln_side", in, 7);
    /* The same loop with an end, so that a defect cannot stop the test. */
    asif_m64_size n = 7;
    while (n < 100 && !asif_m64_ln_try(c.minus, c.y, c.s, c.mb, c.eb, c.mz, c.ez, n)) n *= 2;
    uint32_t got = n < 100 ? asif_m64_ln_side(c.minus, c.y, c.s, c.mb, c.eb, c.mz, c.ez) : 2;
    compare64("ln_side", got, want == 1, in, 7);
}

/* 0 <= 2^(64(n-2)) * ln(m) - r <= 110n, and 1 unit for the table. */
static void mantissa(uint64_t m, asif_m64_size n) {
    uint64_t *r = asif_m64_limbs(n);
    note("ln_mantissa", (uint64_t[]){m, n}, 2);
    asif_m64_ln_mantissa(r, m, n);
    precision(64 * (long)n + 64);
    set_log(lnz, m, 0);
    mpfr_mul_2ui(lnz, lnz, 64 * (n - 2), MPFR_RNDN);
    for (size_t i = 0; i < n; i++) {
        set_word(unit, r[i], 64 * (long)i);
        mpfr_sub(lnz, lnz, unit, MPFR_RNDN);
    }
    int good = mpfr_cmp_d(lnz, -0x1p-60) >= 0 && mpfr_cmp_ui(lnz, 110 * n) <= 0;
    compare64("ln_mantissa", (uint64_t)good, 1, (uint64_t[]){m, n}, 2);
    asif_m64_free(r);
}

/* v = m/2^57 * 2^e for an odd or even v < 2^58. */
static void split(uint64_t v, uint64_t *m, int *e) {
    int z = __builtin_clzll(v);
    *m = z < 6 ? v >> (6 - z) : v << (z - 6);
    *e = 63 - z;
}

/* b^y = z: no size may give an answer. */
static void equal(uint64_t v, unsigned power) {
    uint64_t p = v;
    for (unsigned i = 1; i < power; i++) p *= v;
    Case c = {.y = power};
    split(v, &c.mb, &c.eb);
    split(p, &c.mz, &c.ez);
    c.eb -= 7;
    c.ez -= 7 * (int)power;
    if (side(&c)) abort();
    tries(c, 0);
    if ((power & (power - 1)) == 0) { /* The root. */
        Case d = {.y = 1, .s = (uint32_t)__builtin_ctz(power), .mb = c.mz, .eb = c.ez, .mz = c.mb,
                  .ez = c.eb};
        if (side(&d)) abort();
        tries(d, 0);
    }
    if (c.mb == 1ull << 57) { /* A negative power of a power of two. */
        c.minus = 1;
        c.ez = -c.ez;
        if (side(&c)) abort();
        tries(c, 0);
    }
}

static uint64_t some_mantissa(void) {
    uint64_t r = rng(), one = 1ull << 57;
    switch (rng() % 6) {
        case 0: return one;
        case 1: return one + (r & 7);
        case 2: return 2 * one - 1 - (r & 7);
        case 3: return one + ((r % 32) << 52) - (r >> 63 && r % 32);
        case 4: return one | (r & (one - 1) & ~0x1full); /* A double. */
        default: return one | (r & (one - 1));
    }
}

/* Take y as a neighbor of ln(z)/ln(b) with 64 or 53 bits. */
static void near_y(Case c) {
    precision(700);
    set_log(lnz, c.mz, c.ez);
    if (c.mb) set_log(lnb, c.mb, c.eb);
    else mpfr_set_ui(lnb, 1, MPFR_RNDN);
    if (mpfr_zero_p(lnb) || mpfr_zero_p(lnz)) return;
    mpfr_div(yv, lnz, lnb, MPFR_RNDN);
    c.minus = mpfr_sgn(yv) < 0;
    mpfr_abs(yv, yv, MPFR_RNDN);
    long e = mpfr_get_exp(yv), bits = rng() % 2 ? 64 : 53;
    if (e > bits) return;
    mpfr_mul_2si(yv, yv, bits - e, MPFR_RNDN);
    c.s = (uint32_t)(bits - e);
    uint64_t y = mpfr_get_ui(yv, MPFR_RNDD);
    for (uint64_t k = 0; k < 2; k++)
        if (y + k) one((c.y = y + k, c));
}

/* Take z as a neighbor of b^y with 58 or 54 bits. */
static void near_z(Case c) {
    precision(700);
    if (c.mb) set_log(lnb, c.mb, c.eb);
    else mpfr_set_ui(lnb, 1, MPFR_RNDN);
    set_y(&c);
    mpfr_mul(yv, yv, lnb, MPFR_RNDN);
    if (mpfr_cmp_d(yv, 1e6) > 0 || mpfr_cmp_d(yv, -1e6) < 0) return;
    mpfr_exp(yv, yv, MPFR_RNDN);
    c.ez = (int)mpfr_get_exp(yv) - 1;
    mpfr_mul_2si(yv, yv, 57 - c.ez, MPFR_RNDN);
    c.mz = mpfr_get_ui(yv, MPFR_RNDD);
    one(c);
    if (c.mz + 1 < 1ull << 58) one((c.mz++, c));
    c.mz = (c.mz & ~0x1full) | 0x10; /* A midpoint of two doubles. */
    one(c);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 20000);
    mpfr_inits2(700, lnz, lnb, yv, left, unit, (mpfr_ptr)0);
    static const int exps[] = {0, 1, -1, 2, -2, 3, 127, -149, 1023, 1024, -1074, -1075};
    static const uint64_t ys[] = {0, 1, 2, 3, 1ull << 52, (1ull << 53) - 1, 1ull << 63, ~0ull};
    static const uint32_t shifts[] = {0, 1, 31, 32, 52, 53, 63, 64, 65, 127, 128, 200, 1074, 1200};
    static const uint64_t ms[] = {1ull << 57, (1ull << 57) + 1, 3ull << 56, (1ull << 58) - 1};
    for (size_t i = 0; i < COUNT(ys); i++)
        for (size_t j = 0; j < COUNT(shifts); j++)
            for (size_t k = 0; k < 2 * (COUNT(ms) + 1); k++)
                for (size_t l = 0; l < COUNT(ms); l++) {
                    Case c = {ys[i], k / 2 < COUNT(ms) ? ms[k / 2] : 0, ms[l], exps[rng() % 12],
                              exps[rng() % 12], k & 1, shifts[j]};
                    one(c);
                    c.eb = c.ez = 0;
                    one(c);
                }
    for (asif_m64_size k = 7; k < 40; k++)
        for (uint64_t c = 32; c < 64; c++) {
            mantissa(c << 52, k);
            mantissa((c << 52) + (rng() >> 12), k);
            mantissa(((c + 1) << 52) - 1, k);
        }
    for (uint64_t v = 2; v < 700; v++)
        for (unsigned power = 1; power < 7; power++) equal(v, power);
    for (unsigned long long i = 0; i < n && wrong < 1000; i++) {
        uint64_t r = rng();
        int small = (int)(r >> 8 & 3) - 1;
        Case c = {rng(), r & 1 ? some_mantissa() : 0, some_mantissa(),
                  r & 2 ? small : (int)(r >> 16 & 2047) - 1024,
                  r & 4 ? 0 : (int)(r >> 32 & 2047) - 1074, r >> 7 & 1, 0};
        if (r & 8) { c.mb = 1ull << 57; c.eb = 1; }
        c.s = 54 + (uint32_t)(r >> 48) % (r & 16 ? 12 : 100);
        if (r & 32) c.y >>= 11 + (r >> 60);
        one(c);
        near_y(c);
        near_z(c);
        mantissa(some_mantissa(), 7);
    }
    mpfr_clears(lnz, lnb, yv, left, unit, (mpfr_ptr)0);
    return report("ln_side", wrong ? 0 : n);
}
