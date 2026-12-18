/* Independent cross-check of BFOne.Census.errors. Scan the actual finite
 * nonnegative BF16 words in each product position. No odd decomposition,
 * exponent enumeration, gap test or precomputed count per factor in
 * the census. Check the correction separately at the probed inputs. */
#include "odd_oracle.h"
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { INF = 0x7f80 };
static float wide[INF + 1];
static uint64_t probes, mismatches;

static uint32_t raw(float x) {
    uint32_t u;
    memcpy(&u, &x, 4);
    return u;
}

static float real(uint32_t x) {
    float f;
    memcpy(&f, &x, 4);
    return f;
}

static uint16_t gradual(uint32_t x) {
    unsigned upper = x >> 16, lower = x & 65535;
    return upper + (lower > 32768 || (lower == 32768 && (upper & 1)));
}

/* Finite BF16 operands. The binary32 result can include infinity. */
static uint16_t corrected(uint32_t x, unsigned c) {
    uint32_t a = (c & 32767u) << 16;
    int small = a != 0 && a + 0x08000000u <= (x & 0x7fffffffu);
    unsigned bit = small ? (x >> 31) == (c >> 15) : (x >> 16) & 1;
    return (x + 32767 + bit) >> 16;
}

/* Largest BF16 magnitude in the closed half-step. The subtraction
 * is exact in binary64, including for the smallest normal products. */
static unsigned last(float p) {
    double bound = ((double)real(raw(p) + 1) - p) * 0.5;
    unsigned below = 0, above = INF;
    while (above > below + 1) {
        unsigned test = (below + above) / 2;
        if ((double)wide[test] <= bound) below = test;
        else above = test;
    }
    return below;
}

static void check(unsigned a, unsigned b, unsigned c, int error) {
    float x = wide[a & 32767], y = wide[b & 32767], z = wide[c & 32767];
    uint32_t r = raw(__builtin_fmaf(a >> 15 ? -x : x, b >> 15 ? -y : y, c >> 15 ? -z : z));
    uint16_t exact = exact_fma(1, a, b, c);
    uint16_t twice = gradual(r);
    uint16_t fixed = corrected(r, c);
    if ((twice != exact) != error || fixed != exact) {
        fprintf(stderr, "%04x %04x %04x: %08x -> %04x, corrected %04x, exact %04x, expect error=%d\n",
                a, b, c, r, (unsigned)twice, (unsigned)fixed, (unsigned)exact, error);
        exit(1);
    }
    ++probes;
    mismatches += twice != exact;
}

int main(void) {
    if ((_mm_getcsr() & 0xffc0u) != 0x1f80u) abort();
    for (unsigned x = 0; x <= INF; ++x) wide[x] = real(x << 16);
    uint64_t pairs = 0, errors = 0, over = 0, sub = 0;
    for (unsigned a = 0; a < INF; ++a) {
        for (unsigned b = 0; b < INF; ++b) {
            // Normal products of two 8-bit significands fit binary32
            // exactly. No subnormal product can hide a nonzero addend.
            float p = wide[a] * wide[b];
            uint32_t r = raw(p);
            if ((r & 0xffffu) != 0x8000 || r < 0x00800000) continue;
            unsigned n = last(p);
            if (!n) continue;
            // Four input sign pairs. Only one addend sign per magnitude
            // pushes away from the even endpoint. Probe both directions,
            // including the largest hidden addend and the next word.
            unsigned dir = (r >> 1) & 0x8000;
            ++pairs;
            errors += n;
            if (a < 128 || b < 128) sub += n;
            if (r == 0x7f7f8000) over += n;
            check(a, b, dir, 0);
            check(a, b, dir | 1, 1);
            check(a, b, dir | n, 1);
            check(a, b, dir | (n+1), 0);
            check(a, b, (dir ^ 0x8000) | n, 0);
            check(a ^ 0x8000, b, (dir ^ 0x8000) | n, 1);
            check(a, b ^ 0x8000, (dir ^ 0x8000) | ((n+1)/2), 1);
            check(a ^ 0x8000, b ^ 0x8000, dir | n, 1);
        }
    }
    printf("BF16: %u magnitude products; %" PRIu64 " qualifying signed pairs; "
           "%" PRIu64 " errors (%" PRIu64 " overflow, %" PRIu64 " subnormal factor)\n",
            (unsigned)INF*INF, 4*pairs, 4*errors, 4*over, 4*sub);
    printf("binary32 FMA vs 576-bit oracle: %" PRIu64 " probes, %" PRIu64 " mismatches, all corrected\n",
           probes, mismatches);
    if (4*errors != UINT64_C(732836715056) || 4*pairs != 52600624 ||
        4*over != 30146560 || 4*sub != UINT64_C(4840998856) ||
        probes != 8*pairs || mismatches != 5*pairs) return 1;
    return 0;
}
