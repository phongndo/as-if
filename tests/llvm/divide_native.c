/* Execute the actual scalar and vector functions reflected into Lean.
 * Each pair is tested in all eight supported comparison orientations. */
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "divide_oracle.h"

typedef void batch(const void *, const void *, void *);
struct test {
    const char *name;
    unsigned k, lanes;
    uint64_t c;
    batch *stock, *opt;
};
#if defined(DIFFERENCE)
#include "difference_cases.h"
#if DIFFERENCE == 1
#include "difference-table.h"
static const char *strategy = "difference";
#else
#include "difference_ext-table.h"
static const char *strategy = "promoted difference";
#endif
#elif defined(PROMOTE)
#include "../../experiments/divide/promote.h"
#if PROMOTE == 1
#include "promote-table.h"
static const char *strategy = "promoted wide";
#else
#include "promote_fma-table.h"
static const char *strategy = PROMOTE == 2 ? "promoted FMA" : "promoted mixed";
#endif
#elif defined(RESIDUAL)
#include "residual-table.h"
static const char *strategy = RESIDUAL == 1 ? "residual" : "mixed";
#else
#include "divide-table.h"
static const char *strategy = "division";
#endif

static void check(const struct test *t, unsigned base, uint64_t *seed) {
    unsigned char a[64], b[64], stock[34], opt[34], expected[32];
    struct format f = formats[t->k];
    uint64_t x[32], y[32];
#ifndef DIFFERENCE
    uint64_t mask = 2*f.sign - 1;
#ifdef PROMOTE
    uint64_t cut = promote_floor(t->c);
#else
    uint64_t cut = t->c;
#endif
#endif
    unsigned size = f.width/8;
    for (unsigned i = 0; i < t->lanes; ++i) {
        unsigned j = base + i;
#ifdef DIFFERENCE
        uint64_t u, v;
        difference_pair(f, seed, j, &u, &v);
        uint64_t q = quotient(f, u, subtract(f, v, u));
#else
        uint64_t u = draw(seed) & mask, v = draw(seed) & mask;
        if (j < 1024) {
            u = edge(f, j >> 5);
            v = edge(f, j);
        } else if (t->k == 2 && j == 1024) {
            u = 0x3eaaab47; v = 0x3f8e3965;
#ifdef PROMOTE
        } else if (j == 1025) {
            u = 0x40400000; v = 0x41200000;
        } else if (j == 1026) {
            u = 0x3f800000; v = 0x40000000;
        } else if (j >= 16384 && j < 65536) {
            u = cut + (j % 3) - 1; v = 0x3f800000;
            if (j & 4) {
                u ^= f.sign;
                v ^= f.sign;
            }
#elif defined(RESIDUAL)
        } else if (j == 1025 || j == 1026) {
            u = 1; v = j-1022;
        } else if (j == 1027) {
            v = (uint64_t)(2*f.bias) << f.frac;
            u = v - (UINT64_C(2) << f.frac);
        } else if (j >= 16384 && j < 65536) {
            /* Stress both sides of the magnitude split, including cases
             * where incorrect downscaling would lose a low bit. */
            unsigned k = f.bias + f.frac + 1 - (unsigned)(t->c >> f.frac);
            uint64_t split = (uint64_t)(k+1) << f.frac;
            v = ((split + (v & 1023) - 512) ^ (v & f.sign));
            u = (product(f, v, t->c) + (j % 5) - 2) & mask;
#endif
        } else if (j >= 65536) {
            /* Include all half and BF16 words in both operand positions,
             * then vary the numerator across the rounded product. */
            if (j < 131072) {
                u = j - 65536;
                if (f.width == 16) v = (u * 40503 + 971) & mask;
            } else {
                if (f.width == 16) v = j & mask;
                u = (product(f, v, cut) + (j % 5) - 2) & mask;
            }
        }
        uint64_t q = quotient(f, u, v);
#endif
        x[i] = u; y[i] = v;
        memcpy(a + size*i, &u, size);
        memcpy(b + size*i, &v, size);
#if defined(PROMOTE) || DIFFERENCE == 2
        expected[i] = ordered_gt(formats[3], extend32(q), t->c) ? 0x33 : 0xcc;
#else
        expected[i] = q > t->c && q <= f.inf ? 0x33 : 0xcc;
#endif
    }
    memset(stock, 0x55, sizeof stock);
    memset(opt, 0x55, sizeof opt);
    t->stock(a, b, stock+1);
    t->opt(a, b, opt+1);
    for (unsigned i = 0; i < sizeof opt; ++i) {
        unsigned want = i && i <= t->lanes ? expected[i-1] : 0x55;
        if (stock[i] == want && opt[i] == want) continue;
        unsigned lane = i && i <= t->lanes ? i-1 : 0;
        fprintf(stderr, "%s base=%u byte=%u x=%016" PRIx64 " y=%016" PRIx64
                " threshold=%016" PRIx64 " expected=%02x stock=%02x opt=%02x\n",
                t->name, base, i, x[lane], y[lane], t->c, want, stock[i], opt[i]);
        exit(1);
    }
}

int main(void) {
    if ((_mm_getcsr() & 0xffc0u) != 0x1f80) return 2;
    size_t test_count = sizeof tests / sizeof tests[0];
    enum { count = 262144 };
    for (size_t i = 0; i < test_count; ++i) {
        const struct test *t = tests + i;
        uint64_t seed = UINT64_C(0x2bb67fdfced6c8a3);
        for (unsigned j = 0; j < count; j += t->lanes)
            check(t, j, &seed);
    }
    printf("%s: stock and optimized, %zu shapes x 8 functions, %zu pair/shape "
           "observations matched integer quotient and remainder\n",
           strategy, test_count, test_count * count);
}
