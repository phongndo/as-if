#ifndef ASIF_CUBE_MIDPOINT_H
#define ASIF_CUBE_MIDPOINT_H

/* Reuse the portable integer predicate tested against MPFR in tests/cross/roots.c.
 * It compares x to both cubed midpoints around the observed binary32 result
 * (RN-even, up to 75-bit products). Signed zero and infinity must match exactly.
 * NaNs must be quiet, with either sign and any payload. Flags are unobserved. */
#include "../../kernels/cuda/root_check.h"

/* The smallest positive subnormal cannot be a cube root. Nonzero finite
 * magnitudes have roots between 2^-50 and 2^43. */
#define CUBE_SENTINEL UINT32_C(1)

typedef struct {
    uint64_t checked, mismatches, nans, unchanged_signaling, changed_payload;
    uint32_t first_x, first_y;
} CubeCounts;

/* For generated inputs, reconstruct each word as base + i on the host.
 * Return the first remaining sentinel index, or n if all words were checked. */
static inline uint32_t cube_check_words(CubeCounts *counts, const uint32_t *inputs,
                                        uint32_t base, const uint32_t *outputs, uint32_t n) {
    for (uint32_t i = 0; i < n; ++i) {
        uint32_t x = inputs ? inputs[i] : base + i;
        uint32_t y = outputs[i];
        if (y == CUBE_SENTINEL) return i;
        if ((x & 0x7fffffffu) > 0x7f800000u) {
            ++counts->nans;
            counts->unchanged_signaling += (x == y && !(x & 0x00400000u));
            counts->changed_payload += ((x ^ y) & 0x803fffffu) != 0;
        }
        if (!asif_accept_cbrt(x, y)) {
            if (!counts->mismatches) {
                counts->first_x = x;
                counts->first_y = y;
            }
            ++counts->mismatches;
        }
        ++counts->checked;
    }
    return n;
}

#endif
