#define _POSIX_C_SOURCE 200809L
#include "clock.h"
#include "difference_cases.h"
#include <immintrin.h>
#include <string.h>

/* Generate expected bytes independently of both compiled filters.
 * The threshold is the exact binary64 comparison word, including when
 * it is the extension of a narrow constant (e.g. 0.3f). */
static uint64_t around(struct format f, uint64_t x, uint64_t y, uint64_t c,
                       int difference, uint64_t perturbation) {
    if (difference) {
        uint64_t two = (uint64_t)(f.bias+1) << f.frac;
        uint64_t m = two + (c == ((uint64_t)f.bias << f.frac) ? 0 : UINT64_C(1) << (f.frac-1));
        return product(f, x, m) + perturbation - 2;
    }
    return product(f, y, c) + perturbation - 2;
}

void quotient_inputs(unsigned width, void *a, void *b, uint8_t *expected, size_t n,
                     uint64_t threshold, uint64_t cut, unsigned seed, int kind,
                     int difference) {
    if ((width != 32 && width != 64) || (_mm_getcsr() & 0xffc0) != 0x1f80) abort();
    struct format f = formats[width == 32 ? 2 : 3];
    uint64_t state = UINT64_C(0xd1b54a32d192ed03) ^ seed;
    uint64_t unit = UINT64_C(1) << f.frac, mask = 2*f.sign-1;
    unsigned bytes = width/8;
    for (size_t i = 0; i < n; ++i) {
        uint64_t x = draw(&state) & mask, y = draw(&state) & mask;
        if (kind == 0 || kind == 1) {
            /* Four binades for each, with independent signs. */
            x = (x & f.sign) | ((f.bias-3)*unit + (x & (4*unit-1)));
            y = (y & f.sign) | ((f.bias-3)*unit + (y & (4*unit-1)));
            if (kind == 1) {
                uint64_t other = around(f, x, y, cut, difference, draw(&state)%5);
                if (difference) y = other;
                else x = other;
            }
        } else if (kind == 2) {
            if (i < 1024) {
                x = edge(f, (i >> 5) + seed);
                y = edge(f, i + (seed >> 5));
            } else if (difference) {
                difference_pair(f, &state, (unsigned)i, &x, &y);
            } else if (i & 1) {
                x = (product(f, y, cut) + x%5 - 2) & mask;
            }
        } else if (kind == 3) {
            /* Subnormals and the first normal binade, mixed signs. */
            x &= f.sign | (2*unit-1);
            y &= f.sign | (2*unit-1);
        } else if (kind == 4) {
            /* Cross the dispatch boundary for a normal residual cutoff.
             * Include uniform groups on either side and mixed groups. */
            uint64_t e = cut >> f.frac;
            uint64_t top = f.bias+f.frac+1;
            if (difference || e < f.frac+2 || e > top) abort();
            uint64_t split = (1+top-e)*unit;
            unsigned group = (i/16)%4;
            y = (y & f.sign) | (split + (group == 3 ? i%5 : group+1) - 2);
            x = (product(f, y, cut) + x%5 - 2) & mask;
        } else abort();
        memcpy((char *)a + i*bytes, &x, bytes);
        memcpy((char *)b + i*bytes, &y, bytes);
        uint64_t den = difference ? subtract(f, y, x) : y;
        uint64_t q = quotient(f, x, den);
        expected[i] = ordered_gt(formats[3], width == 32 ? extend32(q) : q, threshold);
    }
}

#define TIMER(w,t)                                                               \
typedef void filter##w(const t *, const t *, uint8_t *, size_t, double);          \
uint64_t time##w(filter##w *fn, const t *a, const t *b, uint8_t *dest, size_t n,  \
                 double threshold, size_t reps) {                                \
    if (!reps || (_mm_getcsr() & 0xffc0) != 0x1f80) abort();                      \
    uint64_t start = ns();                                                       \
    for (size_t i = 0; i < reps; ++i) fn(a, b, dest, n, threshold);                \
    uint64_t end = ns();                                                         \
    if ((_mm_getcsr() & 0xffc0) != 0x1f80 || end <= start) abort();               \
    return end - start;                                                          \
}

TIMER(32, float)
TIMER(64, double)
