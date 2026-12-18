/* Independent census for BF16 via p-bit RN-even. Sort every exact
 * product by BF16 midpoint using a monotone scan in binary64. All
 * products and BF16 midpoints fit exactly, including the virtual
 * overflow neighbor. The probes below separately round the exact sum
 * in 576-bit integers, with an unbounded intermediate exponent range. */
#include "odd_oracle.h"
#include <immintrin.h>
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* glibc exposes the symbol even with Clang's GNU compatibility level
 * too low for the _Float128 declarations in math.h. */
extern __float128 fmaf128(__float128, __float128, __float128);
static_assert(sizeof(__float128) == 16 && sizeof(double) == 8);

enum { INF = 0x7f80 };
static double word[INF+1], midpoint[INF];
static exact_uint grid[INF+1], cut[INF];
static unsigned count[INF];
static uint16_t left[INF], right[INF];
static uint64_t probes, errors, f64, f128;

/* Exact unrounded integer unit is 2^-266. Shift right and use the
 * guard bit, sticky bits and retained low bit, then restore the unit. */
static exact_uint intermediate(exact_uint n, unsigned p) {
    if (!n) return 0;
    unsigned bits = 576 - __builtin_clzg(n);
    if (bits <= p) return n;
    unsigned shift = bits-p;
    exact_uint guard = (exact_uint)1 << (shift-1);
    exact_uint q = n >> shift;
    int up = (n & guard) != 0 && ((n & (guard-1)) != 0 || (q & 1) != 0);
    return (q+up) << shift;
}

static unsigned narrow(exact_uint n) {
    unsigned a = 0, b = INF;
    while (a < b) {
        unsigned i = (a+b) / 2;
        if (n > cut[i] || (n == cut[i] && (i&1))) a = i+1;
        else b = i;
    }
    return a;
}

static double signed_word(unsigned x) {
    return x >> 15 ? -word[x & 32767] : word[x];
}

/* Compare the actual binary64 and glibc binary128 FMA bit patterns
 * against the integer rounding, before any narrowing. All the probes
 * below have positive, normal results in either wide format. */
static void check_wide(unsigned p, unsigned a, unsigned b, unsigned c, exact_uint want) {
    double x = signed_word(a), y = signed_word(b), z = signed_word(c);
    unsigned __int128 bits;
    unsigned bias;
    if (p == 53) {
        ++f64;
        double r = __builtin_fma(x, y, z);
        uint64_t raw;
        memcpy(&raw, &r, sizeof r);
        bits = raw;
        bias = 1023;
    } else {
        ++f128;
        __float128 r = fmaf128(x, y, z);
        memcpy(&bits, &r, sizeof r);
        bias = 16383;
    }
    unsigned e = bits >> (p-1);
    unsigned __int128 unit = (unsigned __int128)1 << (p-1);
    unsigned shift = e + 266 - bias - (p-1);
    if (e == 0 || e > 2*bias || shift > 576-p ||
        ((exact_uint)(unit | (bits & (unit-1))) << shift) != want) {
        fprintf(stderr, "wide FMA p=%u: %04x %04x %04x\n", p, a, b, c);
        exit(1);
    }
}

static void probe(unsigned p, unsigned a, unsigned b, unsigned c, int error) {
    if ((a ^ b) >> 15) abort();
    exact_uint prod = grid[a & 32767] * grid[b & 32767], add = grid[c & 0x7fff] << 133;
    if ((c >> 15) && add > prod) abort();
    exact_uint n = c >> 15 ? prod-add : prod+add;
    exact_uint rn = intermediate(n, p);
    if (p == 53 || p == 113) check_wide(p, a, b, c, rn);
    unsigned direct = narrow(n), via = narrow(rn);
    if (direct != exact_fma(1, a, b, c) || (direct != via) != error) {
        fprintf(stderr, "p=%u: %04x %04x %04x -> direct %04x via %04x, expect error=%d\n",
                p, a, b, c, direct, via, error);
        exit(1);
    }
    ++probes;
    errors += direct != via;
}

static void census(void) {
    for (unsigned x = 0; x <= INF; ++x) {
        unsigned e = x >> 7;
        unsigned m = (e ? 128 : 0) + x%128;
        unsigned shift = e ? e-1 : 0;
        word[x] = ldexp((double)m, (int)shift-133);
        grid[x] = (exact_uint)m << shift;
    }
    for (unsigned i = 0; i < INF; ++i) {
        midpoint[i] = (word[i] + word[i+1]) * 0.5;
        cut[i] = (grid[i] + grid[i+1]) << 132;
    }
    for (unsigned a = 0; a < INF; ++a) {
        unsigned i = 0;
        for (unsigned b = 0; b < INF; ++b) {
            double product = word[a] * word[b];
            while (i < INF && midpoint[i] < product) ++i;
            if (i < INF && midpoint[i] == product) {
                ++count[i];
                left[i] = a;
                right[i] = b;
            }
        }
    }
}

static uint64_t total(unsigned p) {
    uint64_t n = 0;
    for (unsigned i = 0; i < INF; ++i) {
        if (!count[i]) continue;
        /* Above the subnormal range, twice the wide half-step
         * subdivides a BF16 step into 2^(p-8) pieces. For i < 128
         * the bound can be loose; even this bound hides no addend. */
        double limit = ldexp(word[i+1]-word[i], 7-(int)p);
        unsigned lo = 0, hi = INF;
        while (lo+1 < hi) {
            unsigned k = (lo+hi)/2;
            if (word[k] <= limit) lo = k;
            else hi = k;
        }
        if (i < 128 && lo) abort();
        n += (uint64_t)count[i] * lo * 4;
        /* For one product per occupied midpoint, check a true tie,
         * the last hidden addend of either sign (when nonzero) and
         * the first visible addend. This includes the overflow tie. */
        unsigned sign = (i&1) << 15;
        probe(p, left[i], right[i], 0, 0);
        if (lo) {
            probe(p, left[i], right[i], sign | lo, 1);
            probe(p, left[i], right[i], (sign ^ 0x8000) | lo, 0);
        }
        probe(p, left[i], right[i], sign | hi, 0);
    }
    return n;
}

int main(void) {
    if ((_mm_getcsr() & 0xffc0u) != 0x1f80u) abort();
    census();
    unsigned occupied = 0;
    for (unsigned i = 0; i < INF; ++i) occupied += count[i] != 0;
    for (unsigned p = 10; p <= 261; ++p) {
        probe(p, 0x7f40, 0x3f81, 0x8001, p < 261);
        if (p <= 24) probe(p, 0x4331, 0x3fd1, 0xbbff, p < 24);
    }
    probe(113, 0x42e8, 0x62d0, 0x010a, 1);
    probe(113, 0xbe40, 0xed3a, 0x9edc, 1);
    uint64_t previous = UINT64_MAX;
    for (unsigned p = 24; p <= 261; ++p) {
        probe(p, 0x7f60, 0x3f92, 0x8001, p < 261);
        uint64_t n = total(p);
        if (n >= previous || (n == 0) != (p == 261)) abort();
        printf("%u %" PRIu64 "\n", p, n);
        previous = n;
    }
    fprintf(stderr, "%u products, %u occupied midpoints, %" PRIu64 " probes, %" PRIu64
            " observed mismatches\n", (unsigned)INF*INF, occupied, probes, errors);
    fprintf(stderr, "%" PRIu64 " binary64 and %" PRIu64 " binary128 FMA words checked\n", f64, f128);
    return ferror(stdout) ? 1 : 0;
}
