/* RN32(1/sqrt(x)), gradual underflow. Only value bits and the quiet
 * NaN class are observable. Integer checks use neither a square root
 * nor the implementation's normalization, estimate or expansion. */
#if defined(DIRECT_ROOT) && DIRECT_ROOT != 8 && DIRECT_ROOT != 16
#error "unsupported direct root width"
#endif
#ifdef DIRECT_ROOT
#include "../../kernels/x86_64/direct_root.h"
#ifdef UNSCALED
#include "direct_seed.h"
#if defined(ROOT8_CONVERT)
#define LIFT_POWER 150
#else
#define LIFT_POWER 24
#endif
#endif
#include <string.h>
#else
#include "../../kernels/x86_64/rsqrt_cr.h"
#endif
#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef __SSE__
#include <xmmintrin.h>
#endif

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
#if defined(ROOT8_CONVERT) || defined(ROOT8_SUBTRACT)
#if DIRECT_ROOT != 8 || !defined(UNSCALED) || (defined(ROOT8_CONVERT) && defined(ROOT8_SUBTRACT))
#error "select one lift for the unscaled AVX2 test"
#endif
#endif
#if defined(UNSCALED) && DIRECT_ROOT == 16
#define DRIVER "unscaled16"
#define DIRECT_ARRAY asif_unscaled_avx512
#elif defined(ROOT8_CONVERT)
#define DRIVER "converted8"
#define DIRECT_ARRAY asif_converted_avx2
#elif defined(ROOT8_SUBTRACT)
#define DRIVER "subtracted8"
#define DIRECT_ARRAY asif_subtracted_avx2
#elif defined(UNSCALED) && DIRECT_ROOT == 8
#define DRIVER "unscaled8"
#define DIRECT_ARRAY asif_unscaled_avx2
#elif defined(DIRECT_ROOT) && DIRECT_ROOT == 16
#define DRIVER "direct16"
#define DIRECT_ARRAY asif_direct_avx512
#elif defined(DIRECT_ROOT) && DIRECT_ROOT == 8
#define DRIVER "direct8"
#define DIRECT_ARRAY asif_direct_avx2
#elif defined(__x86_64__) && defined(__AVX512F__) && !defined(RSQRT_TEST_SCALAR)
#define DRIVER "avx512"
#else
#define DRIVER "scalar"
#endif

#ifdef DIRECT_ROOT
#ifdef UNSCALED
static uint64_t estimates, small;

static void raw_probes(size_t n) {
    for (size_t i = 0; i < n; i += DIRECT_ROOT) {
        float x[DIRECT_ROOT], seed[DIRECT_ROOT], better[DIRECT_ROOT];
        // Include all effective lanes, including a partial vector.
        for (size_t j = 0; j < DIRECT_ROOT; ++j) {
            uint32_t w = i + j < n ? bits(in[i + j]) : 0;
            x[j] = w > 0 && w < INF ? from(w) : 1.0f;
#if DIRECT_ROOT == 8
            if (w && w < M)
#if defined(ROOT8_CONVERT)
                x[j] = (float)(2 * w);
#else
                x[j] *= 0x1p24f;
#endif
#endif
        }
#if DIRECT_ROOT == 16
        __m512 a = _mm512_loadu_ps(x), g = _mm512_rsqrt14_ps(a);
        _mm512_storeu_ps(seed, g);
        _mm512_storeu_ps(better, asif_refine14(a, g));
        const unsigned start = 1024, num = 797, den = 500;
#else
        __m256 a = _mm256_loadu_ps(x), g = _mm256_rsqrt_ps(a);
        _mm256_storeu_ps(seed, g);
        _mm256_storeu_ps(better, asif_refine12(a, g));
        const unsigned start = 6144, num = 151, den = 100;
#endif
        for (size_t j = 0; j < DIRECT_ROOT && i + j < n; ++j) {
            uint32_t w = bits(in[i + j]), v = bits(seed[j]), y = bits(better[j]);
            if (!w || w >= INF)
                continue;
            int lift = DIRECT_ROOT == 8 && w < M ? LIFT_POWER : 0;
            if (!seed_within(w, v, start, 1, lift) || !seed_within(w, y, num, den, lift)) {
                fprintf(stderr, "%s input=%08x lifted=%d g=%08x y=%08x failed bound\n",
                        DRIVER, w, lift, v, y);
                exit(1);
            }
            ++estimates;
            small += w < M;
        }
    }
}

static void checked_estimates(uint64_t count, uint64_t subnormals) {
    if (estimates != count || small != subnormals)
        abort();
    printf("%s seeds and refinements=%" PRIu64 " subnormal=%" PRIu64 " errors=0\n",
           DRIVER, estimates, small);
}

static void negative_control(void) {
    volatile float tiny = from(1);
    float values[8];
    __m256 a = _mm256_set1_ps(tiny), g = _mm256_rsqrt_ps(a);
    _mm256_storeu_ps(values, g);
    if (bits(values[0]) != INF || seed_within(1, INF, 6144, 1, 0))
        abort();
    _mm256_storeu_ps(values, asif_direct_seed12(a, g));
    if (valid(1, bits(values[0])))
        abort();
    printf("%s unlifted VRSQRTPS control rejected\n", DRIVER);
}
#else
// For x=A*2^-23, g=G*2^-25 the squared scaled seed is A*G*G/2^73.
// Test the hardware's contract separately, even if the final value agrees.
static void seeds(void) {
    const uint32_t b = DIRECT_ROOT == 16 ? 1 : 6;
    const __uint128_t low = (__uint128_t)(16384 - b) * (16384 - b) << 45;
    const __uint128_t high = (__uint128_t)(16384 + b) * (16384 + b) << 45;
    const __uint128_t one = (__uint128_t)1 << 73;
    uint64_t count = 0, over = 0, under = 0;
    for (uint32_t u = 0x3f800000u; u < 0x40800000u; u += DIRECT_ROOT) {
        float args[DIRECT_ROOT], guess[DIRECT_ROOT];
        for (unsigned j = 0; j < DIRECT_ROOT; ++j)
            args[j] = from(u + j);
#if DIRECT_ROOT == 16
        __m512 x = _mm512_loadu_ps(args), g = _mm512_rsqrt14_ps(x);
        _mm512_storeu_ps(guess, g);
        float up[16];
        _mm512_storeu_ps(up, asif_direct_up(x, g));
#else
        _mm256_storeu_ps(guess, _mm256_rsqrt_ps(_mm256_loadu_ps(args)));
#endif
        for (unsigned j = 0; j < DIRECT_ROOT; ++j) {
            uint32_t v = bits(guess[j]);
            if (v < 0x3e800000 || v >= 0x40000000)
                abort();
            uint32_t A = (M + (u + j) % M) << ((u + j) / M - 127);
            uint32_t G = (M + v % M) << (v / M - 125);
            __uint128_t p = (__uint128_t)A * G * G;
            if (p < low || p > high) {
                fprintf(stderr, "seed %s x=%08x g=%08x outside bound\n", DRIVER, u + j, v);
                exit(1);
            }
            if (p > one && p - one > over)
                over = (uint64_t)(p - one);
            if (p < one && one - p > under)
                under = (uint64_t)(one - p);
#if DIRECT_ROOT == 16
            if (!valid(u + j, bits(up[j]))) {
                fprintf(stderr, "upward x=%08x got=%08x\n", u + j, bits(up[j]));
                exit(1);
            }
#endif
            ++count;
        }
    }
    if (count != 2 * M || !over || !under)
        exit(1);
    printf("%s squared seed errors times 2^73 [-%" PRIu64 ",+%" PRIu64 "]\n", DRIVER, under, over);
    printf("%s seeds=%" PRIu64 " bound=%u/16384 errors=0\n", DRIVER, count, b);
}

#endif

static void tails(const uint32_t *edges, size_t m) {
    uint32_t checked_tails = 0;
    for (size_t phase = 0; phase < m; ++phase) {
        for (size_t n = 0; n <= 33; ++n) {
            float a[35], z[35];
            memset(a, 0, sizeof a);
            memset(z, 0xa5, sizeof z);
            for (size_t i = 0; i < n; ++i)
                a[i + 1] = from(edges[(i + phase) % m]);
            DIRECT_ARRAY(z + 1, a + 1, n);
            for (size_t i = 0; i < 35; ++i) {
                if (i && i <= n) {
                    if (!valid(bits(a[i]), bits(z[i])))
                        abort();
                    ++checked_tails;
                } else if (bits(z[i]) != 0xa5a5a5a5u)
                    abort();
            }
        }
    }
    if (checked_tails != 11220)
        abort();
    printf("%s tail words=%u guard errors=0\n", DRIVER, checked_tails);
}
#endif

// Phase p places rank i in lane i % 16 with word
// i XOR p XOR (p << (4 + i % 16)). The low nibble recovers the lane.
// The high mask changes only mantissa bits. Across the 16 phases every
// word occupies each lane once, with all positive normals still using
// the vector path. The normal smoke test has no phase.
static unsigned phase = 16;

static void run(size_t n) {
    if (n < 1 || n > STEP) abort();
    memset(out, 0xa5, sizeof(float) * n); // Negative finite poison, invalid even on NaNs.
#ifdef DIRECT_ROOT
    DIRECT_ARRAY(out, in, n);
#ifdef UNSCALED
    raw_probes(n);
#endif
#elif defined(__x86_64__) && defined(__AVX512F__) && !defined(RSQRT_TEST_SCALAR)
    as_if_rsqrtf_cr_avx512(out, in, n);
#else
    for (size_t i = 0; i < n; ++i) out[i] = as_if_rsqrtf_cr_scalar(in[i]);
#endif
    for (size_t i = 0; i < n; ++i) {
        uint32_t x = bits(in[i]), y = bits(out[i]);
        if (phase < 16) {
            unsigned lane = (x & 15u) ^ phase;
            uint32_t rank = (x ^ phase) ^ (phase << (lane + 4));
            if (rank != checked || lane != i % 16) {
                fprintf(stderr, "rsqrt layout %u ordinal=%" PRIu64 " lane=%u word=%08" PRIx32 "\n",
                        phase, checked, lane, x);
                exit(1);
            }
        }
        if (!valid(x, y)) {
            fprintf(stderr, "rsqrt %s x=%08" PRIx32 " got=%08" PRIx32 "\n", DRIVER, x, y);
            exit(1);
        }
        ++checked;
    }
}

static void sweep(uint64_t start, uint64_t end) {
    for (uint64_t off = start; off < end; off += STEP) {
        for (uint32_t i = 0; i < STEP; i++) {
            uint32_t word = (uint32_t)off + i;
            if (phase < 16) word ^= (phase << (4 + i % 16)) | phase;
            in[i] = from(word);
        }
        run(STEP);
    }
}

int main(int argc, char **argv) {
    if (fegetround() != FE_TONEAREST) return 1;
#if defined(__SSE__)
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) {
        fputs("inverse root requires RN, traps masked, FTZ and DAZ off\n", stderr);
        return 2;
    }
#endif
    controls();
#ifdef UNSCALED
    negative_control();
#endif
    int vector = argc >= 2 && !strcmp(argv[1], "--full-avx512");
    if (vector && strcmp(DRIVER, "avx512")) {
        fputs("rsqrt full vector sweep requires the AVX-512 driver\n", stderr);
        return 2;
    }
    if ((argc == 2 && !strcmp(argv[1], "--full")) || (vector && argc <= 3)) {
        phase = 0;
        if (argc == 3) {
            char *end;
            unsigned long p = strtoul(argv[2], &end, 10);
            if (argv[2][0] < '0' || argv[2][0] > '9' || *end || p > 15) return 2;
            phase = (unsigned)p;
        }
        sweep(0, UINT64_C(1) << 32);
        if (checked != UINT64_C(1) << 32) return 1;
#ifdef UNSCALED
        checked_estimates(INF - 1, M - 1);
#endif
        if (vector) printf("rsqrt full phase=%u lanes=16\n", phase);
        printf("rsqrt %s raw words=%" PRIu64 " integer failures=0\n", DRIVER, checked);
        return 0;
    }
    if (argc != 1) return 2;

    // All-normal rows force exponent restoration outside [1,4). A mixed
    // vector in the older driver would take its whole-row scalar fallback.
    for (uint32_t e = 1; e <= 254; ++e) {
        for (uint32_t i = 0; i < 16; i++) in[i] = from(e * M + (M - 1u) * i / 15);
        run(16);
    }
    static const uint32_t edges[] = {
        0x00000000u, 0x80000000u, 0x00000001u, 0x00000002u, 0x007fffffu,
        0x00800000u, 0x00800001u, 0x3f800000u, 0x3f800001u, 0x40000000u,
        0x80000001u, 0x7f7ffffeu, 0x7f7fffffu, 0x7f800000u, 0xbf800000u,
        0xff800000u, 0x7fc00001u, 0x7f800001u, 0x00000003u, 0x40800000u
    };
#ifdef DIRECT_ROOT
#ifndef UNSCALED
    seeds();
#endif
    tails(edges, sizeof edges / sizeof edges[0]);
#endif
    memcpy(in, edges, sizeof edges);
    run(sizeof edges / sizeof edges[0]);
    sweep(0x3f800000u, 0x40800000u);
    if (checked != 16777216 + 4064 + 20) return 1;
#ifdef UNSCALED
    checked_estimates(16777216 + 4064 + 12, 4);
#endif
    printf("rsqrt %s [1,4)=16777216 normal probes=4064 mixed=20 integer failures=0\n", DRIVER);
    return 0;
}
