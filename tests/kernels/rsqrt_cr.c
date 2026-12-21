/* RN32(1/sqrt(x)), gradual underflow. Only value bits and the quiet
 * NaN class are observable. Integer checks use neither a square root
 * nor the implementation's normalization, estimate or expansion. */
#include "../../kernels/x86_64/rsqrt_cr.h"
#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#pragma STDC FP_CONTRACT OFF

_Static_assert(FLT_RADIX == 2 && FLT_MANT_DIG == 24 && sizeof(float) == 4, "binary32");

enum { M = 1 << 23, INF = 0x7f800000, STEP = 65536 };

static uint32_t bits(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof u);
    return u;
}

static float from(uint32_t u) {
    float x;
    memcpy(&x, &u, sizeof x);
    return x;
}

// Sign of x * (m * 2^e)^2 - 1. Both mantissas fit in 25 bits.
// The shift branches avoid UB even on arbitrarily wrong output bits.
static int side(uint32_t a, int scale, uint64_t m, int e) {
    int shift = -scale - 2 * e;
    if (shift >= 75) return -1;
    if (shift < 0) return 1;
    __uint128_t lhs = (__uint128_t)(m * m) * a;
    __uint128_t rhs = (__uint128_t)1 << shift;
    return (lhs > rhs) - (lhs < rhs);
}

static int valid(uint32_t x, uint32_t y) {
    if (x == 0 || x == 0x80000000u) return y == (x | INF);
    if (x == INF) return y == 0;
    if (x > INF) return (y & 0x7fc00000u) == 0x7fc00000u;
    // Every positive finite input has a positive normal result.
    if (y < M || y >= INF) return 0;
    uint32_t a = x < M ? x : M + x % M;
    int scale = x < M ? -149 : (int)(x / M) - 150;
    int e = (int)(y / M) - 150;
    uint32_t b = M + y % M;
    // One binade lower at a power of two (except at min normal).
    int finer = b == M && y > M;
    int lo = side(a, scale, (b << (1 + finer)) - 1u, e - 1 - finer);
    int hi = side(a, scale, 2 * b + 1, e - 1);
    // Both midpoints have an odd significand greater than one.
    // No positive dyadic x makes either squared product equal to one.
    return lo < 0 && hi > 0;
}

static void controls(void) {
    if (!valid(0x40800000u, 0x3f000000u) || valid(0x40800000u, 0x3f400000u) ||
        !valid(0x3f800001u, 0x3f7fffffu) || valid(0x3f800001u, 0x3f800000u) ||
        !valid(3, 0x645105ecu) || valid(3, 0x645105ebu) ||
        valid(0x80000000u, INF) || valid(INF, 0x80000000u) ||
        valid(0xff800000u, 0xff800001u) || valid(0x7f800001u, 0x7f800001u)) {
        fputs("rsqrt integer controls failed\n", stderr);
        exit(1);
    }
}

static float in[STEP], out[STEP];
static uint64_t checked;
#if defined(__x86_64__) && defined(__AVX512F__) && !defined(RSQRT_TEST_SCALAR)
#define DRIVER "avx512"
#else
#define DRIVER "scalar"
#endif

static void run(size_t n) {
    if (n < 1 || n > STEP) abort();
    memset(out, 0xa5, sizeof(float) * n); // Negative finite poison, invalid even on NaNs.
#if defined(__x86_64__) && defined(__AVX512F__) && !defined(RSQRT_TEST_SCALAR)
    as_if_rsqrtf_cr_avx512(out, in, n);
#else
    for (size_t i = 0; i < n; ++i) out[i] = as_if_rsqrtf_cr_scalar(in[i]);
#endif
    for (size_t i = 0; i < n; ++i) {
        uint32_t x = bits(in[i]), y = bits(out[i]);
        if (!valid(x, y)) {
            fprintf(stderr, "rsqrt %s x=%08" PRIx32 " got=%08" PRIx32 "\n", DRIVER, x, y);
            exit(1);
        }
        ++checked;
    }
}

static void sweep(uint64_t start, uint64_t end) {
    for (uint64_t off = start; off < end; off += STEP) {
        for (uint32_t i = 0; i < STEP; i++) in[i] = from((uint32_t)off + i);
        run(STEP);
    }
}

int main(int argc, char **argv) {
    if (fegetround() != FE_TONEAREST) return 1;
    controls();
    if (argc == 2 && !strcmp(argv[1], "--full-avx512") && strcmp(DRIVER, "avx512")) {
        fputs("rsqrt full vector sweep requires the AVX-512 driver\n", stderr);
        return 2;
    }
    if (argc == 2 && (!strcmp(argv[1], "--full") || !strcmp(argv[1], "--full-avx512"))) {
        sweep(0, UINT64_C(1) << 32);
        if (checked != UINT64_C(1) << 32) return 1;
        printf("rsqrt %s raw words=%" PRIu64 " integer failures=0\n", DRIVER, checked);
        return 0;
    }
    if (argc != 1) return 2;

    // All-normal rows force exponent restoration outside [1,4). A mixed
    // vector would take the whole-row scalar fallback instead.
    for (uint32_t e = 1; e <= 254; ++e) {
        for (uint32_t i = 0; i < 16; i++) in[i] = from(e * M + (M - 1u) * i / 15);
        run(16);
    }
    static const uint32_t edges[] = {
        0x00000000u, 0x80000000u, 0x00000001u, 0x00000002u, 0x007fffffu,
        0x00800000u, 0x00800001u, 0x3f800000u, 0x3f800001u, 0x40000000u,
        0x7f000000u, 0x7f7ffffeu, 0x7f7fffffu, 0x7f800000u, 0xbf800000u,
        0xff800000u, 0x7fc00001u, 0x7f800001u, 0x00000003u, 0x40800000u
    };
    memcpy(in, edges, sizeof edges);
    run(sizeof edges / sizeof edges[0]);
    sweep(0x3f800000u, 0x40800000u);
    if (checked != 16777216 + 4064 + 20) return 1;
    printf("rsqrt %s [1,4)=16777216 normal probes=4064 mixed=20 integer failures=0\n", DRIVER);
    return 0;
}
