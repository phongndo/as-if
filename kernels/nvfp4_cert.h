/* Optional offline precision tests on ordinary 9-byte NVFP4 blocks.
 * Return 1 for exactness of every possible partial sum and tree before
 * the two tensor scales. Zero includes failure to certify the input.
 * No guard for a particular set of encoded activation nibbles is implied
 * by rejection. See NVEven.precheck_iff and NVGrid.check_trees_iff.
 */
#ifndef ASIF_NVFP4_CERT_H
#define ASIF_NVFP4_CERT_H
#include "nvfp4.h"

/* Grid units of 2^-9 for a valid scale. */
static inline uint32_t asif_nv_units(uint8_t scale) {
    return asif_nv_mant(scale) << asif_nv_shift(scale);
}

/* Hold only weight scales fixed. Vary all activations and weight codes.
 * Within 256 blocks the total cannot reach the 2^43 saturation point. */
static inline int asif_nv_fp64(const uint8_t *row, unsigned blocks) {
    if (!row || !blocks || blocks > ASIF_NV_MAX_BLOCKS)
        return 0;
    uint64_t sum = 0, limit = (UINT64_C(1) << 43) - 1;
    for (unsigned b = 0; b < blocks; ++b, row += 9) {
        if (*row > 126)
            return 0;
        unsigned w = asif_nv_units(*row);
        unsigned bits = w ? (unsigned)__builtin_ctz(w) : 18;
        uint64_t bound = (UINT64_C(17043521) << bits) + w;
        if (bound < limit)
            limit = bound;
        sum += w;
    }
    return sum <= limit;
}

/* Hold weight codes and both scale arrays fixed. Vary all activation
 * nibbles independently. The largest odd normalized sum is achieved
 * by spending 9 magnitude units at the cheapest odd coefficient.
 * Each 12*c is below 2^43, so even 4096 terms need no saturation. */
static inline int asif_nv_fp32(const uint8_t *row, const uint8_t *x, unsigned blocks) {
    if (!row || !x || !blocks || blocks > ASIF_NV_MAX_BLOCKS)
        return 0;
    uint64_t sum = 0, limit = UINT64_C(1) << 62;
    for (unsigned b = 0; b < blocks; ++b, row += 9, x += 9) {
        if (*row > 126 || *x > 126)
            return 0;
        uint64_t scale = (uint64_t)asif_nv_units(*row) * asif_nv_units(*x);
        for (unsigned i = 0; i < 16; ++i) {
            uint64_t c = scale * asif_nv_abs(asif_nv_code(row, i));
            if (!c)
                continue;
            uint64_t bound = (UINT64_C(1) << (24 + __builtin_ctzll(c))) + 9 * c;
            if (bound < limit)
                limit = bound;
            sum += 12 * c;
        }
    }
    return sum < limit;
}
#endif
