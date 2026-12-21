/* Can the x86-style scaled integer dot use MUL + ADD instead of FMA?
 * See NVGuard.safe_iff. Inputs are valid Q8_0 codes in [-127,127],
 * from 0 to 16 consecutive terms with one nonnegative finite half h.
 * Every E2M1 weight, scale 0..126 and finite accumulator except -0 is
 * allowed. Round to nearest even, value bits only. No flag guarantee. */
#ifndef ASIF_NV_Q8_GUARD_H
#define ASIF_NV_Q8_GUARD_H
#include <stdint.h>

/* Largest odd part over every assignment of the FP4 nibbles.
 * In unnormalized units, find the smallest coefficient in each
 * of the first two occupied bit positions relative to the lowest bit.
 * The second position can be absent. */
static inline unsigned asif_nv_q8_peak(const int8_t *q, unsigned n) {
    unsigned mask = 0, total = 0;
    for (unsigned i = 0; i < n; ++i) {
        unsigned a = q[i] < 0 ? -q[i] : q[i];
        total += a;
        mask |= a;
    }
    if (!mask)
        return 0;
    unsigned step = mask & -mask;
    unsigned first = 128, second = 128;
    for (unsigned i = 0; i < n; ++i) {
        unsigned a = q[i] < 0 ? -q[i] : q[i];
        if (a & step) {
            if (a < first)
                first = a;
        } else if ((a & (step << 1)) && a < second) {
            second = a;
        }
    }
    unsigned odd = 12 * total - 9 * first;
    unsigned even = second < 128 ? (12 * total - 9 * second) / 2 : 0;
    return (odd > even ? odd : even) / step;
}

/* h is the little-endian half bit pattern. The largest possible
 * product in this test is bounded by 12*16*127*2047*15 < 2^30. */
static inline int asif_nv_q8_can_split(const int8_t *q, unsigned n, unsigned h) {
    unsigned m = (h & 1023) | (h >= 1024 ? 1024 : 0);
    if (!m)
        return 1;
    unsigned odd = m / (m & -m);
    return asif_nv_q8_peak(q, n) * odd * 15 < (1u << 24);
}
#endif
