#ifndef AS_IF_SCALE_DOWN_H
#define AS_IF_SCALE_DOWN_H

#include <stdint.h>
#include <string.h>

/* For finite x and s >= 0 return RN-even(x * 2^-s), including gradual
 * underflow. Preserve the input for negative shifts and nonfinite words.
 * Integer operations do not raise IEEE exception flags. The arithmetic
 * model and its connection to scalef are in ScaleRNE.lean. */
static inline uint32_t asif_scale_down_bits(uint32_t u, int s) {
    uint32_t e = (u >> 23) & 255u;
    if (s <= 0 || e == 255u) return u;
    if ((uint32_t)s < e) return u - ((uint32_t)s << 23);
    uint32_t sign = u & 0x80000000u;
    uint32_t k = (uint32_t)s - (e ? e - 1 : 0);
    if (k > 24) return sign;
    uint32_t m = (u & 0x007fffffu) | (e ? 0x00800000u : 0);
    uint32_t bias = (1u << (k - 1)) - 1 + ((m >> k) & 1);
    return sign | ((m + bias) >> k);
}

static inline float asif_scale_pow2_down(float x, int s) {
    uint32_t u;
    memcpy(&u, &x, sizeof(u));
    u = asif_scale_down_bits(u, s);
    memcpy(&x, &u, sizeof(x));
    return x;
}

#endif
