/* Independent checks for the word predicates used in the CUDA suite.
 * This translation unit exercises the host branch, never device code. */
#include "../../kernels/cuda/asif_cuda_math.h"
#include "../../kernels/cuda/root_check.h"
#include <errno.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef ROOT_MPFR
#include <mpfr.h>
#endif

static uint32_t bits(float f) {
    uint32_t u;
    memcpy(&u, &f, 4);
    return u;
}

static uint64_t checked, bad_c, bad_r;
static uint64_t reported;
static void problem(const char *what, uint32_t u, uint32_t y) {
    if (reported++ < 12)
        fprintf(stderr, "%s x=%08" PRIx32 " result=%08" PRIx32 "\n", what, u, y);
}

#ifdef ROOT_MPFR
static mpfr_t input, result;
static void validate(uint32_t x, uint32_t y, int reciprocal) {
    int (*accept)(uint32_t, uint32_t) = reciprocal ? asif_accept_rsqrt : asif_accept_cbrt;
    const char *op = reciprocal ? "rsqrt" : "cbrt";
    if (!accept(x, y)) problem(op, x, y);
    // All nonzero finite answers are normal. Reject both neighbors,
    // including the transition into the binade below. For zero and
    // infinity the other sign is invalid. For NaN require quiet class.
    uint32_t mag = y & 0x7fffffffu;
    if (mag > 0x7f800000u) {
        if (accept(x, 0xff800001u) || accept(x, 0x7f800000u) ||
            !accept(x, 0xffc00001u)) problem("NaN decision", x, y);
    } else {
        if (accept(x, y ^ 0x80000000u)) problem("sign decision", x, y);
        if (mag && mag < 0x7f800000u &&
            (accept(x, y + 1u) || accept(x, y - 1u))) problem("adjacent decision", x, y);
    }
}
#endif

static void test(uint32_t u) {
    float x;
    memcpy(&x, &u, 4);
    uint32_t c = bits(asif_cbrtf_cr(x));
    uint32_t r = bits(asif_rsqrtf_cr(x));
    ++checked;
    if (!asif_accept_cbrt(u, c)) {
        ++bad_c;
        problem("host cbrt", u, c);
    }
    if (!asif_accept_rsqrt(u, r)) {
        ++bad_r;
        problem("host rsqrt", u, r);
    }
#ifdef ROOT_MPFR
    mpfr_set_flt(input, x, MPFR_RNDN);
    mpfr_cbrt(result, input, MPFR_RNDN);
    validate(u, bits(mpfr_get_flt(result, MPFR_RNDN)), 0);
    mpfr_rec_sqrt(result, input, MPFR_RNDN);
    // MPFR returns +infinity for both zero signs. Here -0 maps to -infinity.
    validate(u, u == 0x80000000u ? 0xff800000u : bits(mpfr_get_flt(result, MPFR_RNDN)), 1);
#endif
}

static uint64_t bound(const char *str) {
    char *end;
    errno = 0;
    uint64_t n = strtoull(str, &end, 16);
    if (errno || str == end || *end || n > (UINT64_C(1) << 32)) exit(2);
    return n;
}

int main(int argc, char **argv) {
    if (fegetround() != FE_TONEAREST || asif_accept_cbrt(0x7f800001u,0x7f800001u)
        || asif_accept_rsqrt(0x3f800000u,0x3f800001u)
        || !asif_accept_cbrt(1,0x26a14518u)) return 2;
#ifdef ROOT_MPFR
    mpfr_init2(input, 24);
    mpfr_init2(result, 24);
    printf("MPFR %s nearest-even, p=24\n", mpfr_get_version());
#endif
    if (argc == 3) {
        uint64_t a = bound(argv[1]), b = bound(argv[2]);
        if (a >= b) return 2;
        for (uint64_t i = a; i != b; ++i) test((uint32_t)i);
        printf("range=%" PRIx64 "..%" PRIx64 " ", a, b);
        if (checked != b-a) return 2;
    } else if (argc == 1) {
        const uint32_t frac[] = {
            0,1,2,3,5,6,7,9,31,0x100,0x3fffff,0x400000,0x400001,
            0x555555,0x7ffffd,0x7ffffe,0x7fffff
        };
        for (uint32_t i = 0; i < 512; ++i)
            for (size_t j = 0; j < sizeof(frac)/sizeof(*frac); ++j)
                test((i << 23) | frac[j]);
        for (uint32_t i = 0; i < 65536; ++i) test(0x3f800000u+i);
        for (uint32_t i = 0; i < 1048576; ++i) test(0x9e3779b9u*i);
    } else return 2;
#ifdef ROOT_MPFR
    mpfr_clears(input, result, (mpfr_ptr)0);
    mpfr_free_cache();
#endif
    printf("checked=%" PRIu64 " host_cbrt_wrong=%" PRIu64 " host_rsqrt_wrong=%" PRIu64 "\n",
           checked, bad_c, bad_r);
    return reported != 0;
}
