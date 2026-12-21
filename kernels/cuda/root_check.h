/* Binary32 RN-even result checks independent of the root implementation.
 * Test both midpoints with integer arithmetic. No libm, floating-point
 * candidate assumptions, __int128 or device-specific integer intrinsics. */
#ifndef ASIF_ROOT_CHECK_H
#define ASIF_ROOT_CHECK_H

#include <stdint.h>

#if defined(__CUDACC__)
#define ROOT_FN static __host__ __device__ __forceinline__
#else
#define ROOT_FN static inline
#endif

/* Compare m*m*t to w * 2^s. Here 2^24 - 1 <= m < 2^25, 0 < t < 2^25,
 * 0 < w < 2^24. At most 75 bits on the left. For a negative shift
 * even w is smaller than m. Split only exact unsigned products. */
ROOT_FN int asif_root_cmp(uint32_t m, uint32_t t, uint32_t w, int s) {
    if (s < 0) return 1;
    if (s >= 75) return -1;
    uint64_t sq = (uint64_t)m * m;
    uint64_t p = (uint64_t)(uint32_t)sq * t;
    uint64_t q = (sq >> 32) * t + (p >> 32);
    uint64_t low = (q << 32) | (uint32_t)p;
    uint64_t high = q >> 32;
    uint64_t right_low = s < 64 ? (uint64_t)w << s : 0;
    uint64_t right_high = s >= 64 ? (uint64_t)w << (s - 64)
                                   : (s ? (uint64_t)w >> (64 - s) : 0);
    if (high != right_high) return high < right_high ? -1 : 1;
    return (low > right_low) - (low < right_low);
}

/* Positive finite nonzero x; the result must be normal. At a power
 * of two above the smallest normal, the lower spacing is halved.
 * The sign tested is midpoint^3 - x or x * midpoint^2 - 1. */
ROOT_FN int asif_root_cell(uint32_t x, uint32_t y, int reciprocal) {
    if (y < 0x00800000u || y >= 0x7f800000u) return 0;
    uint32_t mx = (x & 0x7fffffu) | (x >= 0x800000u ? 0x800000u : 0);
    int ex = x < 0x800000u ? -149 : (int)(x >> 23) - 150;
    uint32_t my = (y & 0x7fffffu) | 0x800000u;
    int ey = (int)(y >> 23) - 150;
    int half_spacing = (my == 0x800000u && y != 0x800000u);
    uint32_t lm = (my << (1 + half_spacing)) - 1;
    uint32_t hm = (my << 1) + 1;
    int le = ey - 1 - half_spacing, he = ey - 1;
    int lo = reciprocal ? asif_root_cmp(lm, mx, 1, -ex - 2*le)
                        : asif_root_cmp(lm, lm, mx, ex - 3*le);
    int hi = reciprocal ? asif_root_cmp(hm, mx, 1, -ex - 2*he)
                        : asif_root_cmp(hm, hm, mx, ex - 3*he);
    return (y & 1) ? lo < 0 && hi > 0 : lo <= 0 && hi >= 0;
}

/* Quiet NaN, any sign or payload. No exception flags or errno. */
ROOT_FN int asif_accept_cbrt(uint32_t x, uint32_t y) {
    uint32_t a = x & 0x7fffffffu;
    if (a > 0x7f800000u) return (y & 0x7fc00000u) == 0x7fc00000u;
    if (!a || a == 0x7f800000u) return x == y;
    if ((x ^ y) >> 31) return 0;
    return asif_root_cell(a, y & 0x7fffffffu, 0);
}

ROOT_FN int asif_accept_rsqrt(uint32_t x, uint32_t y) {
    uint32_t a = x & 0x7fffffffu;
    if (!a) return y == (x | 0x7f800000u);
    if ((x >> 31) || x > 0x7f800000u) return (y & 0x7fc00000u) == 0x7fc00000u;
    if (x == 0x7f800000u) return y == 0;
    return asif_root_cell(x, y, 1);
}
#undef ROOT_FN
#endif
