#define _GNU_SOURCE
#include <assert.h>
#include <fenv.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "../../kernels/x86_64/hypot.h"
#include "live.h"

static uint64_t rng_state = 0x243f6a8885a308d3ULL;

static uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}

/* Verify that h is the exact IEEE-754 RN-even binary32 hypot(x, y) by the
 * integer and Sterbenz boundary test, without libm. */
static void check_f32_cr(float x, float y, float h, const char *ctx) {
    uint32_t ax = as_if_f32_bits(x) & 0x7fffffffu;
    uint32_t ay = as_if_f32_bits(y) & 0x7fffffffu;
    uint32_t hb = as_if_f32_bits(h);
    if (ax == 0x7f800000u || ay == 0x7f800000u) {
        if (hb != 0x7f800000u) {
            fprintf(stderr, "FAIL %s: hypotf(%08x,%08x) expected +Inf got %08x\n",
                    ctx, as_if_f32_bits(x), as_if_f32_bits(y), hb);
            exit(1);
        }
        return;
    }
    if (ax > 0x7f800000u || ay > 0x7f800000u) {
        if ((hb & 0x7fffffffu) <= 0x7f800000u) {
            fprintf(stderr, "FAIL %s: hypotf(%08x,%08x) expected NaN got %08x\n",
                    ctx, as_if_f32_bits(x), as_if_f32_bits(y), hb);
            exit(1);
        }
        return;
    }
    if ((hb >> 31) != 0 || hb > 0x7f800000u) {
        fprintf(stderr, "FAIL %s: hypotf(%08x,%08x) negative/NaN %08x\n",
                ctx, as_if_f32_bits(x), as_if_f32_bits(y), hb);
        exit(1);
    }
    if (hb == 0x7f800000u) {
        if (as_if_hypotf_le_exact(x, y, as_if_bits_f32(0x7f7fffffu))) {
            fprintf(stderr, "FAIL %s: hypotf(%08x,%08x) overflowed to +Inf wrongly\n",
                    ctx, as_if_f32_bits(x), as_if_f32_bits(y));
            exit(1);
        }
        return;
    }
    bool lt = as_if_hypotf_lt_exact(x, y, h);
    bool le = as_if_hypotf_le_exact(x, y, h);
    if (lt || !le) {
        fprintf(stderr, "FAIL %s: hypotf(%08x,%08x) = %08x (lt=%d le=%d)\n",
                ctx, as_if_f32_bits(x), as_if_f32_bits(y), hb, (int)lt, (int)le);
        exit(1);
    }
}

static void check_f64_cr(double x, double y, double h, const char *ctx) {
    uint64_t ax = as_if_f64_bits(x) & 0x7fffffffffffffffULL;
    uint64_t ay = as_if_f64_bits(y) & 0x7fffffffffffffffULL;
    uint64_t hb = as_if_f64_bits(h);
    if (ax == 0x7ff0000000000000ULL || ay == 0x7ff0000000000000ULL) {
        if (hb != 0x7ff0000000000000ULL) {
            fprintf(stderr, "FAIL %s: hypot(%016llx,%016llx) expected +Inf got %016llx\n",
                    ctx, (unsigned long long)as_if_f64_bits(x),
                    (unsigned long long)as_if_f64_bits(y), (unsigned long long)hb);
            exit(1);
        }
        return;
    }
    if (ax > 0x7ff0000000000000ULL || ay > 0x7ff0000000000000ULL) {
        if ((hb & 0x7fffffffffffffffULL) <= 0x7ff0000000000000ULL) {
            fprintf(stderr, "FAIL %s: hypot(%016llx,%016llx) expected NaN got %016llx\n",
                    ctx, (unsigned long long)as_if_f64_bits(x),
                    (unsigned long long)as_if_f64_bits(y), (unsigned long long)hb);
            exit(1);
        }
        return;
    }
    if ((hb >> 63) != 0 || hb > 0x7ff0000000000000ULL) {
        fprintf(stderr, "FAIL %s: hypot(%016llx,%016llx) negative/NaN %016llx\n",
                ctx, (unsigned long long)as_if_f64_bits(x),
                (unsigned long long)as_if_f64_bits(y), (unsigned long long)hb);
        exit(1);
    }
    if (hb == 0x7ff0000000000000ULL) {
        if (as_if_hypot_le_exact(x, y, as_if_bits_f64(0x7fefffffffffffffULL))) {
            fprintf(stderr, "FAIL %s: hypot(%016llx,%016llx) overflowed wrongly\n",
                    ctx, (unsigned long long)as_if_f64_bits(x),
                    (unsigned long long)as_if_f64_bits(y));
            exit(1);
        }
        return;
    }
    bool lt = as_if_hypot_lt_exact(x, y, h);
    bool le = as_if_hypot_le_exact(x, y, h);
    if (lt || !le) {
        fprintf(stderr, "FAIL %s: hypot(%016llx,%016llx) = %016llx (lt=%d le=%d)\n",
                ctx, (unsigned long long)as_if_f64_bits(x),
                (unsigned long long)as_if_f64_bits(y), (unsigned long long)hb,
                (int)lt, (int)le);
        exit(1);
    }
}

/* 1. Four Pythagorean halfway ties proved in Lean, and their neighbors. */
static void test_pythagorean_ties(void) {
    /* Binary32 even & odd ties: (3k, 4k, 5k) with 5k = 2*M + 1 in [2^24, 2^25):
     * k = 3355447 => 3k = 10066341, 4k = 13421788, 5k = 16777235 = 2*8388617 + 1 (odd M -> rounds UP to even 8388618)
     * k = 3355449 => 3k = 10066347, 4k = 13421796, 5k = 16777245 = 2*8388622 + 1 (even M -> rounds DOWN to even 8388622) */
    const uint32_t k32[2] = {3355447u, 3355449u};
    for (int t = 0; t < 2; t++) {
        float x = ldexpf((float)(3u * k32[t]), -24);
        float y = ldexpf((float)(4u * k32[t]), -24);
        uint32_t M = (5u * k32[t] - 1u) / 2u; /* in [2^23, 2^24) */
        uint32_t r_dn_bits = (127u << 23) | (M - (1u << 23));
        uint32_t r_up_bits = r_dn_bits + 1u;
        float r_dn = as_if_bits_f32(r_dn_bits);
        float r_up = as_if_bits_f32(r_up_bits);
        float exact_expected = (M & 1u) ? r_up : r_dn;

        float h_cr = as_if_hypotf_cr_scalar(x, y);
        assert(as_if_f32_bits(h_cr) == as_if_f32_bits(exact_expected));
        check_f32_cr(x, y, h_cr, "tie32");

        /* Check < r_up: true iff tie rounded DOWN to r_dn (i.e. M even, r_up odd) */
        assert(as_if_hypotf_lt_exact(x, y, r_up) == ((M & 1u) == 0u));
        assert(as_if_hypotf_le_exact(x, y, r_dn) == ((M & 1u) == 0u));
        assert(as_if_hypotf_lt_exact(x, y, r_dn) == false);
        assert(as_if_hypotf_le_exact(x, y, r_up) == true);

        /* Also test directly through as_if_hypotf_lt_block16 + as_if_hypotf_lt_array */
        float vx[16], vy[16];
        for (int i = 0; i < 16; i++) {
            vx[i] = as_if_bits_f32(as_if_f32_bits(x) + (uint32_t)(i - 8));
            vy[i] = y;
        }
        uint16_t res_bits[1] = {0};
        uint64_t amb_log[2];
        as_if_hypotf_lt_array(vx, vy, res_bits, 16, r_up, amb_log);
        for (int i = 0; i < 16; i++) {
            bool got = ((res_bits[0] >> i) & 1u) != 0;
            bool exp = as_if_hypotf_lt_exact(vx[i], vy[i], r_up);
            assert(got == exp);
        }
        /* Check block16 never gives a wrong answer with amb == 0 on ties */
        as_if_hypotf_plan plan = as_if_hypotf_make_plan(r_up);
        assert(plan.fast_ok);
        uint16_t b_res = 0, b_amb = 0;
        uint32_t ret = as_if_hypotf_lt_block16(vx, vy, &b_res, &b_amb, plan.r, plan.neg_cut, plan.eps);
        assert(ret == (uint32_t)b_amb);
        assert((b_amb & (1u << 8)) != 0); /* exact tie lane 8 must be flagged ambiguous */
        for (int i = 0; i < 16; i++) {
            if (((b_amb >> i) & 1u) == 0) {
                bool got = ((b_res >> i) & 1u) != 0;
                assert(got == as_if_hypotf_lt_exact(vx[i], vy[i], r_up));
            }
        }
        /* Check formally verified ELF block as_if_hypotf_cr_block8 on exact ties */
        float cr_out[8] = {0};
        uint32_t cr_slow = as_if_hypotf_cr_block8(vx + 4, vy + 4, cr_out);
        assert(cr_slow < 256u);
        assert((cr_slow & (1u << 4)) != 0); /* lane 4 (vx[8]) is exact tie -> must be flagged slow */
        for (int i = 0; i < 8; i++) {
            if (((cr_slow >> i) & 1u) == 0)
                check_f32_cr(vx[4 + i], vy[4 + i], cr_out[i], "cr_block8_tie");
        }
    }

    /* Binary64 even & odd ties (matching AsIf/Float/Hypot.lean):
     * k = 1801439850948199 => M = 4503599627370497 (odd -> rounds UP to 0x3ff0000000000002)
     * k = 1801439850948201 => M = 4503599627370502 (even -> rounds DOWN to 0x3ff0000000000006) */
    const uint64_t k64[2] = {1801439850948199ULL, 1801439850948201ULL};
    for (int t = 0; t < 2; t++) {
        double x = ldexp((double)(3ULL * k64[t]), -53);
        double y = ldexp((double)(4ULL * k64[t]), -53);
        uint64_t M = (5ULL * k64[t] - 1ULL) / 2ULL;
        uint64_t r_dn_bits = (1023ULL << 52) | (M - (1ULL << 52));
        uint64_t r_up_bits = r_dn_bits + 1ULL;
        double r_dn = as_if_bits_f64(r_dn_bits);
        double r_up = as_if_bits_f64(r_up_bits);
        double exact_expected = (M & 1ULL) ? r_up : r_dn;

        double h_cr = as_if_hypot_cr_scalar(x, y);
        assert(as_if_f64_bits(h_cr) == as_if_f64_bits(exact_expected));
        check_f64_cr(x, y, h_cr, "tie64");

        assert(as_if_hypot_lt_exact(x, y, r_up) == ((M & 1ULL) == 0ULL));
        assert(as_if_hypot_le_exact(x, y, r_dn) == ((M & 1ULL) == 0ULL));
        assert(as_if_hypot_lt_exact(x, y, r_dn) == false);
        assert(as_if_hypot_le_exact(x, y, r_up) == true);

        double vx[8], vy[8];
        for (int i = 0; i < 8; i++) {
            vx[i] = as_if_bits_f64(as_if_f64_bits(x) + (uint64_t)(i - 4));
            vy[i] = y;
        }
        uint8_t res_bits[1] = {0};
        uint64_t amb_log[2];
        as_if_hypot_lt_array(vx, vy, res_bits, 8, r_up, amb_log);
        for (int i = 0; i < 8; i++) {
            bool got = ((res_bits[0] >> i) & 1u) != 0;
            bool exp = as_if_hypot_lt_exact(vx[i], vy[i], r_up);
            assert(got == exp);
        }
        as_if_hypot_plan plan = as_if_hypot_make_plan(r_up);
        assert(plan.fast_ok);
        uint8_t b_res = 0, b_amb = 0;
        uint32_t ret = as_if_hypot_lt_block8(vx, vy, &b_res, &b_amb, plan.r, plan.neg_cut, plan.eps);
        assert(ret == (uint32_t)b_amb);
        assert((b_amb & (1u << 4)) != 0); /* exact tie lane 4 must be flagged ambiguous */
        for (int i = 0; i < 8; i++) {
            if (((b_amb >> i) & 1u) == 0) {
                bool got = ((b_res >> i) & 1u) != 0;
                assert(got == as_if_hypot_lt_exact(vx[i], vy[i], r_up));
            }
        }
    }
}

/* 2. Guard-page memory-safety test for as_if_hypotf_lt_block16 and as_if_hypot_lt_block8. */
static void test_guard_pages(void) {
    long pg = sysconf(_SC_PAGESIZE);
    assert(pg >= 4096);
    uint8_t *buf = mmap(NULL, (size_t)(2 * pg), PROT_READ | PROT_WRITE,
                        MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(buf != MAP_FAILED);
    assert(mprotect(buf + pg, (size_t)pg, PROT_NONE) == 0);

    /* Place 64-byte input right against the PROT_NONE page boundary */
    float *fx = (float *)(buf + pg - 64);
    uint8_t *buf2 = mmap(NULL, (size_t)(2 * pg), PROT_READ | PROT_WRITE,
                         MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(buf2 != MAP_FAILED);
    assert(mprotect(buf2 + pg, (size_t)pg, PROT_NONE) == 0);
    float *fy = (float *)(buf2 + pg - 64);

    /* Place 2-byte output right against PROT_NONE page boundary */
    uint8_t *buf3 = mmap(NULL, (size_t)(2 * pg), PROT_READ | PROT_WRITE,
                         MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(buf3 != MAP_FAILED);
    assert(mprotect(buf3 + pg, (size_t)pg, PROT_NONE) == 0);
    uint16_t *out_res16 = (uint16_t *)(buf3 + pg - 2);
    uint8_t *buf4 = mmap(NULL, (size_t)(2 * pg), PROT_READ | PROT_WRITE,
                         MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(buf4 != MAP_FAILED);
    assert(mprotect(buf4 + pg, (size_t)pg, PROT_NONE) == 0);
    uint16_t *out_amb16 = (uint16_t *)(buf4 + pg - 2);

    for (int i = 0; i < 16; i++) {
        fx[i] = 0.5f * (float)(i - 8) / 8.0f;
        fy[i] = 0.7f * (float)(7 - i) / 8.0f;
    }
    as_if_hypotf_plan p32 = as_if_hypotf_make_plan(1.0f);
    uint32_t ret32 = as_if_hypotf_lt_block16(fx, fy, out_res16, out_amb16, p32.r, p32.neg_cut, p32.eps);
    assert(ret32 == (uint32_t)*out_amb16);
    for (int i = 0; i < 16; i++) {
        if (((*out_amb16 >> i) & 1u) == 0)
            assert((((*out_res16 >> i) & 1u) != 0) == as_if_hypotf_lt_exact(fx[i], fy[i], 1.0f));
    }

    /* Now 64-bit block8 right against PROT_NONE page boundary (1-byte outputs) */
    double *dx = (double *)(buf + pg - 64);
    double *dy = (double *)(buf2 + pg - 64);
    uint8_t *out_res8 = buf3 + pg - 1;
    uint8_t *out_amb8 = buf4 + pg - 1;
    for (int i = 0; i < 8; i++) {
        dx[i] = 0.5 * (double)(i - 4) / 4.0;
        dy[i] = 0.7 * (double)(3 - i) / 4.0;
    }
    as_if_hypot_plan p64 = as_if_hypot_make_plan(1.0);
    uint32_t ret64 = as_if_hypot_lt_block8(dx, dy, out_res8, out_amb8, p64.r, p64.neg_cut, p64.eps);
    assert(ret64 == (uint32_t)*out_amb8);
    for (int i = 0; i < 8; i++) {
        if (((*out_amb8 >> i) & 1u) == 0)
            assert((((*out_res8 >> i) & 1u) != 0) == as_if_hypot_lt_exact(dx[i], dy[i], 1.0));
    }

    /* Guard-page test for 32-byte reads/write of as_if_hypotf_cr_block8 */
    float *cr_x = (float *)(buf + pg - 32);
    float *cr_y = (float *)(buf2 + pg - 32);
    float *cr_o = (float *)(buf3 + pg - 32);
    for (int i = 0; i < 8; i++) {
        cr_x[i] = 0.3f * (float)(i + 1);
        cr_y[i] = 0.4f * (float)(8 - i);
    }
    uint32_t cr_ret = as_if_hypotf_cr_block8(cr_x, cr_y, cr_o);
    assert(cr_ret < 256u);
    for (int i = 0; i < 8; i++) {
        if (((cr_ret >> i) & 1u) == 0)
            check_f32_cr(cr_x[i], cr_y[i], cr_o[i], "cr_block8_guard");
    }

    munmap(buf, (size_t)(2 * pg));
    munmap(buf2, (size_t)(2 * pg));
    munmap(buf3, (size_t)(2 * pg));
    munmap(buf4, (size_t)(2 * pg));
}

/* 3. Adversarial edge-case matrix: NaNs, +-Inf (incl. hypot(+-Inf, NaN) = +Inf),
 *    signed zeros, subnormals, FLT_MAX/DBL_MAX, powers of 2, all thresholds. */
static void test_special_values(void) {
    const uint32_t vals32[] = {
        0x00000000u, 0x80000000u, /* +0, -0 */
        0x00000001u, 0x80000001u, /* +-FLT_TRUE_MIN */
        0x007fffffu, 0x00800000u, /* max subnormal, min normal */
        0x3f000000u, 0xbf000000u, /* +-0.5 */
        0x3f3504f3u, 0x3f3504f4u, /* ~1/sqrt(2) */
        0x3f7fffffu, 0x3f800000u, 0x3f800001u, /* 1-ulp, 1, 1+ulp */
        0x5f000000u, 0x7f7fffffu, 0xff7fffffu, /* large, +-FLT_MAX */
        0x7f800000u, 0xff800000u, /* +Inf, -Inf */
        0x7fc00000u, 0xffc00001u, 0x7f800001u, /* qNaN, -qNaN, sNaN */
    };
    const size_t nv32 = sizeof(vals32) / sizeof(vals32[0]);
    const uint32_t radii32[] = {
        0xbf800000u, 0x80000000u, 0x00000000u, 0x00000001u, 0x00800000u,
        0x3f7fffffu, 0x3f800000u, 0x3f800001u, 0x40000000u, 0x40490fdbu,
        0x5b000000u, 0x7f7fffffu, 0x7f800000u, 0x7fc00000u,
    };
    const size_t nr32 = sizeof(radii32) / sizeof(radii32[0]);

    size_t n_pairs32 = nv32 * nv32;
    float *xs32 = calloc(n_pairs32 + 16, sizeof(float));
    float *ys32 = calloc(n_pairs32 + 16, sizeof(float));
    float *hs32 = calloc(n_pairs32 + 16, sizeof(float));
    uint16_t *bits32 = calloc((n_pairs32 + 31) / 16, sizeof(uint16_t));
    uint64_t *amb32 = calloc((n_pairs32 + 31) / 16, sizeof(uint64_t));

    size_t idx = 0;
    for (size_t i = 0; i < nv32; i++) {
        for (size_t j = 0; j < nv32; j++) {
            xs32[idx] = as_if_bits_f32(vals32[i]);
            ys32[idx] = as_if_bits_f32(vals32[j]);
            idx++;
        }
    }
    /* Test CR hypotf on all special pairs (including hypot(+-Inf, NaN) = +Inf). */
    as_if_hypotf_cr_array(xs32, ys32, hs32, n_pairs32);
    for (size_t i = 0; i < n_pairs32; i++)
        check_f32_cr(xs32[i], ys32[i], hs32[i], "special32");
    /* Also test ELF as_if_hypotf_cr_block8 directly on all special pairs */
    for (size_t i = 0; i + 8 <= n_pairs32; i += 8) {
        float bo[8];
        uint32_t sm = as_if_hypotf_cr_block8(xs32 + i, ys32 + i, bo);
        assert(sm < 256u);
        for (size_t lane = 0; lane < 8; lane++) {
            if (((sm >> lane) & 1u) == 0)
                check_f32_cr(xs32[i + lane], ys32[i + lane], bo[lane], "cr_block8_special");
        }
    }

    /* Test hypotf < r across all radii & array lengths */
    for (size_t ir = 0; ir < nr32; ir++) {
        float r = as_if_bits_f32(radii32[ir]);
        as_if_hypotf_lt_array(xs32, ys32, bits32, n_pairs32, r, amb32);
        for (size_t i = 0; i < n_pairs32; i++) {
            bool got = ((bits32[i >> 4] >> (i & 15)) & 1u) != 0;
            bool exp = as_if_hypotf_lt_exact(xs32[i], ys32[i], r);
            if (got != exp) {
                fprintf(stderr, "FAIL special32 lt: x=%08x y=%08x r=%08x got=%d exp=%d\n",
                        as_if_f32_bits(xs32[i]), as_if_f32_bits(ys32[i]), radii32[ir],
                        (int)got, (int)exp);
                exit(1);
            }
            /* Cross-check against exact CR hypotf */
            if (!isnan(hs32[i]) && !isnan(r)) {
                assert(exp == (hs32[i] < r));
            } else {
                assert(exp == false);
            }
        }
    }
    free(xs32); free(ys32); free(hs32); free(bits32); free(amb32);

    /* Same for binary64 */
    const uint64_t vals64[] = {
        0x0000000000000000ULL, 0x8000000000000000ULL,
        0x0000000000000001ULL, 0x8000000000000001ULL,
        0x000fffffffffffffULL, 0x0010000000000000ULL,
        0x3fe0000000000000ULL, 0xbfe0000000000000ULL,
        0x3fe6a09e667f3bccULL, 0x3fe6a09e667f3bcdULL,
        0x3fefffffffffffffULL, 0x3ff0000000000000ULL, 0x3ff0000000000001ULL,
        0x5f00000000000000ULL, 0x7fefffffffffffffULL, 0xffefffffffffffffULL,
        0x7ff0000000000000ULL, 0xfff0000000000000ULL,
        0x7ff8000000000000ULL, 0xfff8000000000001ULL, 0x7ff0000000000001ULL,
    };
    const size_t nv64 = sizeof(vals64) / sizeof(vals64[0]);
    const uint64_t radii64[] = {
        0xbff0000000000000ULL, 0x8000000000000000ULL, 0x0000000000000000ULL,
        0x0000000000000001ULL, 0x0010000000000000ULL, 0x3fefffffffffffffULL,
        0x3ff0000000000000ULL, 0x3ff0000000000001ULL, 0x4000000000000000ULL,
        0x400921fb54442d18ULL, 0x5f00000000000000ULL, 0x7fefffffffffffffULL,
        0x7ff0000000000000ULL, 0x7ff8000000000000ULL,
    };
    const size_t nr64 = sizeof(radii64) / sizeof(radii64[0]);

    size_t n_pairs64 = nv64 * nv64;
    double *xs64 = calloc(n_pairs64 + 8, sizeof(double));
    double *ys64 = calloc(n_pairs64 + 8, sizeof(double));
    double *hs64 = calloc(n_pairs64 + 8, sizeof(double));
    uint8_t *bits64 = calloc((n_pairs64 + 15) / 8, sizeof(uint8_t));
    uint64_t *amb64 = calloc((n_pairs64 + 15) / 8, sizeof(uint64_t));

    idx = 0;
    for (size_t i = 0; i < nv64; i++) {
        for (size_t j = 0; j < nv64; j++) {
            xs64[idx] = as_if_bits_f64(vals64[i]);
            ys64[idx] = as_if_bits_f64(vals64[j]);
            idx++;
        }
    }
    as_if_hypot_cr_array(xs64, ys64, hs64, n_pairs64);
    for (size_t i = 0; i < n_pairs64; i++)
        check_f64_cr(xs64[i], ys64[i], hs64[i], "special64");

    for (size_t ir = 0; ir < nr64; ir++) {
        double r = as_if_bits_f64(radii64[ir]);
        as_if_hypot_lt_array(xs64, ys64, bits64, n_pairs64, r, amb64);
        for (size_t i = 0; i < n_pairs64; i++) {
            bool got = ((bits64[i >> 3] >> (i & 7)) & 1u) != 0;
            bool exp = as_if_hypot_lt_exact(xs64[i], ys64[i], r);
            if (got != exp) {
                fprintf(stderr, "FAIL special64 lt: x=%016llx y=%016llx r=%016llx got=%d exp=%d\n",
                        (unsigned long long)as_if_f64_bits(xs64[i]),
                        (unsigned long long)as_if_f64_bits(ys64[i]),
                        (unsigned long long)radii64[ir], (int)got, (int)exp);
                exit(1);
            }
            if (!isnan(hs64[i]) && !isnan(r)) {
                assert(exp == (hs64[i] < r));
            } else {
                assert(exp == false);
            }
        }
    }
    free(xs64); free(ys64); free(hs64); free(bits64); free(amb64);
}

/* 4. Adversarial dense boundary sweeps (100k+ pairs right on the circle boundary)
 *    + arbitrary tail lengths & unaligned pointers + 3D hypot3 verification */
static void test_adversarial_sweeps(void) {
    const size_t N = 65536;
    float *x32 = aligned_alloc(64, (N + 16) * sizeof(float));
    float *y32 = aligned_alloc(64, (N + 16) * sizeof(float));
    float *z32 = aligned_alloc(64, (N + 16) * sizeof(float));
    float *h32 = aligned_alloc(64, (N + 16) * sizeof(float));
    uint16_t *b32 = calloc((N + 31) / 16, sizeof(uint16_t));
    uint64_t *amb = calloc((N + 31) / 8, sizeof(uint64_t));

    const float test_r32[] = {1.0f, nextafterf(1.0f, 0.0f), nextafterf(1.0f, 2.0f),
                              3.1415927f, ldexpf(1.0f, -40), ldexpf(1.0f, 40)};
    for (size_t ir = 0; ir < sizeof(test_r32) / sizeof(test_r32[0]); ir++) {
        float r = test_r32[ir];
        for (size_t i = 0; i < N; i++) {
            /* 50% adversarial points right on the circle x^2 + y^2 ~ r^2 +- few ULPs */
            if (i & 1) {
                double theta = (double)(xorshift64() & 0xffffffffu) * (1.5707963267948966 / 4294967296.0);
                float cx = (float)((double)r * cos(theta));
                float sy = (float)((double)r * sin(theta));
                int32_t jitter = (int32_t)(xorshift64() % 11) - 5;
                uint32_t xb = as_if_f32_bits(cx);
                uint32_t yb = as_if_f32_bits(sy);
                if (xb > 10 && xb < 0x7f7ffff0u) xb += (uint32_t)jitter;
                if (xorshift64() & 1) xb ^= 0x80000000u;
                if (xorshift64() & 1) yb ^= 0x80000000u;
                x32[i] = as_if_bits_f32(xb);
                y32[i] = as_if_bits_f32(yb);
                z32[i] = (i % 4 == 0) ? 0.0f : (float)((double)r * 0.1 * sin(theta * 3.0));
            } else {
                double u = ((double)(int64_t)(xorshift64() >> 11) / (double)(1ULL << 53) - 0.5) * 3.0;
                double v = ((double)(int64_t)(xorshift64() >> 11) / (double)(1ULL << 53) - 0.5) * 3.0;
                double w = ((double)(int64_t)(xorshift64() >> 11) / (double)(1ULL << 53) - 0.5) * 3.0;
                x32[i] = (float)(u * (double)r);
                y32[i] = (float)(v * (double)r);
                z32[i] = (float)(w * (double)r);
            }
        }
        /* Test full array + odd tail lengths + unaligned offset */
        const size_t lens[] = {0, 1, 15, 16, 17, 31, 32, 33, 63, N};
        for (size_t il = 0; il < sizeof(lens) / sizeof(lens[0]); il++) {
            size_t len = lens[il];
            size_t off = (il & 3);
            if (off + len > N) off = 0;
            as_if_hypotf_lt_array(x32 + off, y32 + off, b32, len, r, amb);
            for (size_t i = 0; i < len; i++) {
                bool got = ((b32[i >> 4] >> (i & 15)) & 1u) != 0;
                bool exp = as_if_hypotf_lt_exact(x32[off + i], y32[off + i], r);
                assert(got == exp);
            }
        }
        /* Test 3D hypot3 < r */
        as_if_hypotf3_lt_array(x32, y32, z32, b32, N, r);
        for (size_t i = 0; i < N; i++) {
            bool got = ((b32[i >> 4] >> (i & 15)) & 1u) != 0;
            bool exp = as_if_hypotf3_lt_exact(x32[i], y32[i], z32[i], r);
            assert(got == exp);
        }
        /* Test correctly-rounded hypotf on all N adversarial pairs */
        as_if_hypotf_cr_array(x32, y32, h32, N);
        for (size_t i = 0; i < N; i++)
            check_f32_cr(x32[i], y32[i], h32[i], "sweep32");
    }
    free(x32); free(y32); free(z32); free(h32); free(b32);

    /* Same for binary64 */
    double *x64 = aligned_alloc(64, (N + 8) * sizeof(double));
    double *y64 = aligned_alloc(64, (N + 8) * sizeof(double));
    double *h64 = aligned_alloc(64, (N + 8) * sizeof(double));
    uint8_t *b64 = calloc((N + 15) / 8, sizeof(uint8_t));

    const double test_r64[] = {1.0, nextafter(1.0, 0.0), nextafter(1.0, 2.0),
                               3.141592653589793, ldexp(1.0, -300), ldexp(1.0, 300)};
    size_t glibc_scalar_f64_errors = 0;
    for (size_t ir = 0; ir < sizeof(test_r64) / sizeof(test_r64[0]); ir++) {
        double r = test_r64[ir];
        for (size_t i = 0; i < N; i++) {
            if (i & 1) {
                double theta = (double)(xorshift64() >> 11) * (1.5707963267948966 / (double)(1ULL << 53));
                double cx = r * cos(theta);
                double sy = r * sin(theta);
                int64_t jitter = (int64_t)(xorshift64() % 11) - 5;
                uint64_t xb = as_if_f64_bits(cx);
                uint64_t yb = as_if_f64_bits(sy);
                if (xb > 10ULL && xb < 0x7feffffffffffff0ULL) xb += (uint64_t)jitter;
                if (xorshift64() & 1) xb ^= 0x8000000000000000ULL;
                if (xorshift64() & 1) yb ^= 0x8000000000000000ULL;
                x64[i] = as_if_bits_f64(xb);
                y64[i] = as_if_bits_f64(yb);
            } else {
                double u = ((double)(int64_t)(xorshift64() >> 11) / (double)(1ULL << 53) - 0.5) * 3.0;
                double v = ((double)(int64_t)(xorshift64() >> 11) / (double)(1ULL << 53) - 0.5) * 3.0;
                x64[i] = u * r;
                y64[i] = v * r;
            }
        }
        const size_t lens[] = {0, 1, 7, 8, 9, 15, 16, 17, 31, N};
        for (size_t il = 0; il < sizeof(lens) / sizeof(lens[0]); il++) {
            size_t len = lens[il];
            size_t off = (il & 3);
            if (off + len > N) off = 0;
            as_if_hypot_lt_array(x64 + off, y64 + off, b64, len, r, amb);
            for (size_t i = 0; i < len; i++) {
                bool got = ((b64[i >> 3] >> (i & 7)) & 1u) != 0;
                bool exp = as_if_hypot_lt_exact(x64[off + i], y64[off + i], r);
                assert(got == exp);
            }
        }
        as_if_hypot_cr_array(x64, y64, h64, N);
        for (size_t i = 0; i < N; i++) {
            check_f64_cr(x64[i], y64[i], h64[i], "sweep64");
            if (ir == 0 && i < 4096) {
                double gh = hypot(x64[i], y64[i]);
                if (as_if_f64_bits(gh) != as_if_f64_bits(h64[i]))
                    glibc_scalar_f64_errors++;
            }
        }
    }
    free(x64); free(y64); free(h64); free(b64); free(amb);
    /* Direct test of formally verified branchless widened binary64 Sterbenz block
     * as_if_hypotf_lt_f64_block8 across even & odd r, subnormals, FLT_MAX, Inf, NaN, ties */
    const uint32_t f64b8_rs[] = {
        0x00000001u, 0x00000002u, 0x007fffffu, 0x00800000u,
        0x3f7fffffu, 0x3f800000u, 0x3f800001u, 0x40490fdbu, 0x7f7ffffeu, 0x7f7fffffu
    };
    float bx[8], by[8];
    for (size_t ir = 0; ir < sizeof(f64b8_rs) / sizeof(f64b8_rs[0]); ir++) {
        uint32_t rb = f64b8_rs[ir];
        float rf = as_if_bits_f32(rb);
        double rd = (double)rf;
        double m = 0.5 * ((double)as_if_bits_f32(rb - 1u) + rd);
        double m2 = m * m;
        /* Fixed special-values block: ±0, subnormal, boundary, FLT_MAX, ±Inf, NaN */
        const uint32_t sx[8] = {0x00000000u, 0x80000001u, rb - 1u, rb, 0x3f3504f3u, 0x7f7fffffu, 0x7f800000u, 0x7fc00005u};
        const uint32_t sy[8] = {0x80000000u, 0x00000001u, 0x00000000u, 0x00000000u, 0x3f3504f3u, 0x7f7fffffu, 0x7fc00005u, 0xff800000u};
        for (int i = 0; i < 8; i++) { bx[i] = as_if_bits_f32(sx[i]); by[i] = as_if_bits_f32(sy[i]); }
        uint32_t mask = as_if_hypotf_lt_f64_block8(bx, by, rb & 1u, rd, m2);
        for (int i = 0; i < 8; i++) {
            bool got = ((mask >> i) & 1u) != 0;
            bool exp = as_if_hypotf_lt_exact(bx[i], by[i], rf);
            assert(got == exp);
        }
        /* 256 adversarial near-circle blocks (2,048 pairs per radius) */
        for (int blk = 0; blk < 256; blk++) {
            for (int i = 0; i < 8; i++) {
                double th = (double)(xorshift64() >> 11) * (1.5707963267948966 / (double)(1ULL << 53));
                uint32_t xb = as_if_f32_bits((float)(rd * cos(th)));
                uint32_t yb = as_if_f32_bits((float)(rd * sin(th)));
                int32_t jx = (int32_t)(xorshift64() % 11) - 5;
                int32_t jy = (int32_t)(xorshift64() % 11) - 5;
                if (xb > 10u && xb < 0x7f7ffff0u) xb += (uint32_t)jx;
                if (yb > 10u && yb < 0x7f7ffff0u) yb += (uint32_t)jy;
                if (xorshift64() & 1) xb ^= 0x80000000u;
                if (xorshift64() & 1) yb ^= 0x80000000u;
                bx[i] = as_if_bits_f32(xb);
                by[i] = as_if_bits_f32(yb);
            }
            uint32_t msk = as_if_hypotf_lt_f64_block8(bx, by, rb & 1u, rd, m2);
            for (int i = 0; i < 8; i++) {
                bool got = ((msk >> i) & 1u) != 0;
                bool exp = as_if_hypotf_lt_exact(bx[i], by[i], rf);
                assert(got == exp);
            }
        }
    }
    printf("hypot kernel suite PASS: ties, guard-pages, specials, 393216x2 adversarial sweeps, 3D hypot3, CR hypotf/hypot, F64-Sterbenz block8 "
           "(info: glibc scalar hypot differed on %zu/4096 near-circle f64 pairs)\n",
           glibc_scalar_f64_errors);
}

/* hypot(x, y, z) < r for normal r, decided in integers and apart from the
 * kernel's own fallback. Each coordinate is 0 or at least 2^-20 r, so all are
 * multiples of 2^(e-43), where 2^e <= r < 2^(e+1). */
static bool below(float x, float y, float z, float r) {
    const int scale = 43 - ilogbf(r);
    const float v[3] = {x, y, z};
    __uint128_t sum = 0;
    for (int i = 0; i < 3; i++) {
        double t = ldexp(fabs((double)v[i]), scale);
        assert(t < 0x1p45 && t == floor(t));
        sum += (__uint128_t)(uint64_t)t * (uint64_t)t;
    }
    /* A tie with the midpoint below r rounds to r exactly when r is even. */
    double m = ldexp(0.5 * ((double)r + (double)nextafterf(r, 0.0f)), scale);
    assert(m == floor(m));
    __uint128_t cut = (__uint128_t)(uint64_t)m * (uint64_t)m;
    return sum < cut || (sum == cut && (as_if_f32_bits(r) & 1u) != 0);
}

/* A coordinate within 5 ulp of v, of either sign, or 0 if it is tiny. */
static float near(double v, float r) {
    float a = (float)v;
    if (a < ldexpf(r, -20))
        return 0.0f;
    a = as_if_bits_f32(as_if_f32_bits(a) + (uint32_t)(xorshift64() % 11) - 5u);
    return (xorshift64() & 1) ? -a : a;
}

static void expect_below(bool got, bool want, float x, float y, float z, float r, const char *ctx) {
    if (got == want)
        return;
    fprintf(stderr, "FAIL %s: x=%08x y=%08x z=%08x r=%08x got=%d want=%d\n", ctx,
            as_if_f32_bits(x), as_if_f32_bits(y), as_if_f32_bits(z), as_if_f32_bits(r),
            (int)got, (int)want);
    exit(1);
}

/* 5. Error margins. Points lie within a few ulp of the circle or the sphere.
 *    The array functions rarely show a margin that is too small, because they
 *    recompute everything after an unclear block, so look at the row itself:
 *    every lane it does not flag must be right. */
static void test_margins(void) {
    enum { N = 65536 };
    static float x[N], y[N], z[N];
    static uint16_t bits[N / 16], unclear[N / 16];
    static uint64_t amb[N / 8];
    const float radii[] = {1.0f, 0x1.fffffep-1f, 0x1.000002p0f, 1.5f, 1.7320508f, 1.9999f,
                           0x1.fffffep0f, 3.1415927f, 0x1.8p-40f, 0x1.a8p40f};
    const double quarter = 1.5707963267948966 / (double)(1ULL << 53);
    size_t clear = 0;
    for (size_t ir = 0; ir < sizeof(radii) / sizeof(radii[0]); ir++) {
        const float r = radii[ir];
        for (int sphere = 0; sphere < 2; sphere++) {
            for (size_t i = 0; i < N; i++) {
                double a = (double)(xorshift64() >> 11) * quarter;
                double b = sphere ? (double)(xorshift64() >> 11) * quarter : 0.0;
                x[i] = near((double)r * cos(b) * cos(a), r);
                y[i] = near((double)r * cos(b) * sin(a), r);
                z[i] = sphere ? near((double)r * sin(b), r) : 0.0f;
            }
            if (!sphere) {
                as_if_hypotf_plan plan = as_if_hypotf_make_plan(r);
                assert(plan.fast_ok);
                memset(unclear, 0, sizeof(unclear));
                uint64_t n_amb = as_if_hypotf_lt_row(x, y, bits, amb, N / 16, plan.r,
                                                     plan.neg_cut, plan.eps);
                for (uint64_t k = 0; k < n_amb; k++)
                    unclear[amb[k] >> 16] = (uint16_t)(amb[k] & 0xffffu);
                for (size_t i = 0; i < N; i++) {
                    bool want = below(x[i], y[i], 0.0f, r);
                    expect_below(as_if_hypotf_lt_exact(x[i], y[i], r), want, x[i], y[i], 0.0f, r,
                                 "exact 2D");
                    if ((unclear[i >> 4] >> (i & 15)) & 1u)
                        continue;
                    clear++;
                    expect_below(((bits[i >> 4] >> (i & 15)) & 1u) != 0, want, x[i], y[i], 0.0f, r,
                                 "unflagged lane");
                }
            }
            as_if_hypotf3_lt_array(x, y, z, bits, N, r);
            for (size_t i = 0; i < N; i++) {
                bool want = below(x[i], y[i], z[i], r);
                expect_below(((bits[i >> 4] >> (i & 15)) & 1u) != 0, want, x[i], y[i], z[i], r,
                             "3D array");
                expect_below(as_if_hypotf3_lt_exact(x[i], y[i], z[i], r), want, x[i], y[i], z[i], r,
                             "exact 3D");
            }
        }
    }
    assert(clear > 0);

    /* The two ties of part 1 in the third function, in every order */
    const uint32_t ks[2] = {3355447u, 3355449u};
    for (int t = 0; t < 2; t++) {
        const float a = ldexpf((float)(3u * ks[t]), -24), b = ldexpf((float)(4u * ks[t]), -24);
        const float r = as_if_bits_f32(((127u << 23) | ((5u * ks[t] - 1u) / 2u - (1u << 23))) + 1u);
        const float p[4] = {a, b, 0.0f, a};
        for (int i = 0; i < 2; i++) {
            bool want = below(a, b, 0.0f, r);
            assert(want == (t == 1));
            expect_below(as_if_hypotf3_lt_exact(p[i], p[i + 1], p[i + 2], r), want, p[i], p[i + 1],
                         p[i + 2], r, "3D tie");
            expect_below(as_if_hypotf3_lt_exact(p[i + 1], p[i], p[i + 2], r), want, p[i + 1], p[i],
                         p[i + 2], r, "3D tie");
        }
    }
    printf("hypot margins PASS: %zu unflagged lanes near the circle and %zu points near the sphere\n",
           clear, (size_t)N * (sizeof(radii) / sizeof(radii[0])));
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        if (strcmp(argv[2], "as_if_hypotf_lt_block16") == 0)
            return dump_live_text((uintptr_t)&as_if_hypotf_lt_block16,
                                  (uintptr_t)as_if_hypotf_lt_block16_end);
        if (strcmp(argv[2], "as_if_hypotf_lt_row") == 0)
            return dump_live_text((uintptr_t)&as_if_hypotf_lt_row,
                                  (uintptr_t)as_if_hypotf_lt_row_end);
        if (strcmp(argv[2], "as_if_hypot_lt_block8") == 0)
            return dump_live_text((uintptr_t)&as_if_hypot_lt_block8,
                                  (uintptr_t)as_if_hypot_lt_block8_end);
        if (strcmp(argv[2], "as_if_hypot_lt_row") == 0)
            return dump_live_text((uintptr_t)&as_if_hypot_lt_row,
                                  (uintptr_t)as_if_hypot_lt_row_end);
        if (strcmp(argv[2], "as_if_hypotf_lt_f64_block8") == 0)
            return dump_live_text((uintptr_t)&as_if_hypotf_lt_f64_block8,
                                  (uintptr_t)as_if_hypotf_lt_f64_block8_end);
        if (strcmp(argv[2], "as_if_hypotf_cr_block8") == 0)
            return dump_live_text((uintptr_t)&as_if_hypotf_cr_block8,
                                  (uintptr_t)as_if_hypotf_cr_block8_end);
        return 2;
    }
    test_pythagorean_ties();
    test_guard_pages();
    test_special_values();
    test_adversarial_sweeps();
    test_margins();
    return 0;
}
