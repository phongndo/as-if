#ifndef ASIF_TEST_HYPOT_EXACT_H
#define ASIF_TEST_HYPOT_EXACT_H

#include <stdint.h>

/* A finite magnitude has value sig * 2^(exp - 150), including subnormals. */
static inline int hypot_exp(uint32_t u) {
    return (u >> 23) ? (int)(u >> 23) : 1;
}

static inline uint64_t hypot_sig(uint32_t u) {
    return (u & 0x7fffffu) | (u >> 23 ? 0x800000u : 0u);
}

/* RN32(sqrt(x^2 + y^2)) < r, ties to even, for positive finite binary32
 * radius r. Work on words only. NaNs and infinities cannot pass. */
static inline uint32_t hypot_lt_bits(uint32_t x, uint32_t y, uint32_t r) {
    x &= 0x7fffffffu;
    y &= 0x7fffffffu;
    if (r == 0 || r >= 0x7f800000u || x >= r || y >= r) return 0;
    uint32_t hi = x > y ? x : y, lo = x > y ? y : x;
    int p = hypot_exp(r - 1);
    if (hypot_exp(hi) + 1 < p) return 1; /* both below prev(r)/2 */

    /* Units of half the spacing below r. The midpoint and larger input
     * are integers of at most 25 bits. Only the smaller square may have
     * a fractional part. Keep a sticky bit for exact midpoint ties. */
    uint64_t m = hypot_sig(r - 1) + (hypot_sig(r) << (hypot_exp(r) - p));
    uint64_t a = hypot_sig(hi) << (hypot_exp(hi) + 1 - p);
    uint64_t b = hypot_sig(lo);
    uint64_t b2 = b * b;
    int shift = 2 * (hypot_exp(lo) + 1 - p);
    int sticky = 0;
    if (shift >= 0) {
        b2 <<= shift; /* at most two */
    } else {
        int drop = shift <= -48 ? 48 : -shift;
        sticky = (b2 >> drop << drop) != b2;
        b2 >>= drop;
    }
    uint64_t sum = a * a + b2;
    return sum < m * m || (sum == m * m && !sticky && (r & 1u));
}

#endif
