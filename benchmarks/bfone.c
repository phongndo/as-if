/* Supplemental inputs and observations for the BF16-only study.
 * Reuse the earlier narrow-FMA generator and timer without modification.
 * The independent oracle is the sole source of expected results. */
#include "../tests/llvm/odd_oracle.h"
#include <immintrin.h>
#include <stdlib.h>

typedef void row(const uint16_t *, const uint16_t *, const uint16_t *, uint16_t *, size_t);
extern void inputs(uint16_t *, uint16_t *, uint16_t *, uint16_t *, size_t, unsigned, int, int);
extern uint64_t measure(row *, const uint16_t *, const uint16_t *, const uint16_t *,
                        uint16_t *, size_t, size_t);

static uint32_t draw(uint32_t *s) {
    *s ^= *s << 13;
    *s ^= *s >> 17;
    *s ^= *s << 5;
    return *s;
}

static uint16_t finite_word(uint32_t *s) {
    uint16_t v;
    do v = draw(s); while ((v & 0x7fff) >= 0x7f80);
    return v;
}

static float wide(uint16_t x) {
    return __builtin_bit_cast(float, (uint32_t)x << 16);
}

static uint32_t rn(uint16_t x, uint16_t y, uint16_t z) {
    return __builtin_bit_cast(uint32_t, __builtin_fmaf(wide(x), wide(y), wide(z)));
}

void bfone_inputs(uint16_t *a, uint16_t *b, uint16_t *c, uint16_t *expected,
                  size_t n, unsigned seed, unsigned mode, uint64_t counts[6]) {
    if ((_mm_getcsr() & 0xffc0) != 0x1f80 || mode > 6) abort();
    if (mode <= 2) inputs(a, b, c, expected, n, seed, 1, mode);
    uint32_t state = 0xb9712c91 ^ seed;
    unsigned hit16 = 0, hit32 = 0;
    for (unsigned j = 0; j < 6; ++j) counts[j] = 0;
    for (size_t i = 0; i < n; ++i) {
        if (mode == 3) {
            a[i] = finite_word(&state);
            b[i] = finite_word(&state);
            c[i] = finite_word(&state);
        }
        if (mode == 4) {
            // Guaranteed halfway: an exact tie or a hidden perturbation.
            unsigned x = draw(&state);
            a[i] = 0x3fc0 | (x & 0x8000);
            // Keep the product below 2 so the BF16 step is 2^-7.
            b[i] = 0x3f81 | ((x >> 16) & 0x801e);
            c[i] = (x & 3) ? (0x1780 | ((x >> 1) & 0x8000)) : 0;
        }
        if (mode == 5 || mode == 6) {
            // Ordinary distribution conditioned on no halfway result.
            do {
                unsigned x = draw(&state), y = draw(&state), z = draw(&state);
                a[i] = (x & 0x8000) | (0x3f00 + x % 256);
                b[i] = (y & 0x8000) | (0x3f80 + y % 128);
                c[i] = (z & 0x8000) | (0x3f00 + z % 256);
            } while ((rn(a[i], b[i], c[i]) & 0xffff) == 0x8000);
            if (mode == 6 && (draw(&state) >> 27) == 0) {
                a[i] = 0x3fc0;
                b[i] = 0x3f83;
                c[i] = 0x1780;
            }
        }
        if (mode >= 3) expected[i] = exact_fma(1, a[i], b[i], c[i]);
        uint32_t r = rn(a[i], b[i], c[i]);
        if ((r & 0x7fffffff) > 0x7f800000) abort();
        uint16_t d = (r + 32767 + ((r >> 16) & 1)) >> 16;
        unsigned hit = (r & 0xffff) == 0x8000;
        if ((mode == 4 && !hit) || (mode == 5 && hit) || (!hit && d != expected[i])) abort();
        counts[0] += hit;
        counts[1] += d != expected[i];
        counts[2] += !(r & 0x7f800000) && (d & 0x7fff);
        hit16 |= hit;
        hit32 |= hit;
        if (i % 16 == 15 || i+1 == n) { counts[3] += hit16; hit16 = 0; }
        if (i % 32 == 31 || i+1 == n) { counts[4] += hit32; hit32 = 0; }
        counts[5] += (expected[i] & 0x7fff) == 0x7f80;
    }
}

uint64_t bfone_measure(row *f, const uint16_t *a, const uint16_t *b, const uint16_t *c,
                       uint16_t *out, size_t n, size_t reps) {
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) abort();
    uint64_t dt = measure(f, a, b, c, out, n, reps);
    if (!dt || (_mm_getcsr() & 0xffc0) != 0x1f80) abort();
    return dt;
}
