// Independent integer acceptance tests for binary32 reciprocal square root.
// Do not implement the candidate here. See benchmarks/direct-cuda-plan.md.
#pragma once
#if defined(__CUDACC__)
#define ROOT_INLINE __host__ __device__ inline
#else
#define ROOT_INLINE inline
#endif

namespace root_oracle {
using U64 = unsigned long long;
static constexpr unsigned unit = 1u << 23, inf = 0x7f800000;

struct Parts {
    unsigned m;
    int e;
};

// Positive finite word as m * 2^(e-23), 2^23 <= m < 2^24.
ROOT_INLINE Parts parts(unsigned w) {
    if (w >= unit)
        return {unit | (w & (unit - 1)), int(w >> 23) - 127};
    int e = -126;
    while (w && w < unit) {
        w *= 2;
        --e;
    }
    return {w, e};
}

// Compare x*m^2 to c*2^k. x and m are <=25 bits, c <=53 bits.
// In the only callers k is between 0 and 26, so both sides fit 128 bits.
ROOT_INLINE int compare(unsigned x, unsigned m, U64 c, int k) {
    const U64 square = U64(m) * m;
    const U64 lo = x * square;
#ifdef __CUDA_ARCH__
    const U64 hi = __umul64hi(x, square);
#else
    const U64 hi = static_cast<U64>((static_cast<__uint128_t>(x) * square) >> 64);
#endif
    const U64 rhs = c << k;
    const U64 upper = k ? c >> (64 - k) : 0;
    if (hi != upper)
        return hi > upper ? 1 : -1;
    return int(lo > rhs) - int(lo < rhs);
}

ROOT_INLINE bool valid(unsigned w, unsigned y) {
    if (!w || w >= inf || y < unit || y >= inf)
        return false;
    auto x = parts(w), z = parts(y);
    int gap = x.e + 2 * z.e;
    // Any correct answer satisfies -2 <= gap <= 0. Widen the
    // admission check at binade edges, then compare both midpoints.
    if (gap < -3 || gap > 1)
        return false;
    // upper = (2m+1)*2^(e-24). At a power of two a predecessor is
    // only half as far away, so lower = (4m-1)*2^(e-25).
    const bool seam = z.m == unit;
    const unsigned below = (seam ? 4 : 2) * z.m - 1;
    // m at either midpoint is odd and greater than one. Multiplying
    // its square by x.m cannot give a power of two, so no ties exist.
    const U64 one = 1ull << 50;
    return compare(x.m, below, one, 21 - gap + 2 * int(seam)) < 0 &&
           compare(x.m, 2 * z.m + 1, one, 21 - gap) > 0;
}

// Test the theorem's squared seed condition for radius b/4 in units
// of 2^-24, without evaluating a floating-point error.
ROOT_INLINE bool seed(unsigned w, unsigned g, unsigned b) {
    if (!w || w >= inf || g < unit || g >= inf || b > 16)
        return false;
    auto x = parts(w), z = parts(g);
    int gap = x.e + 2 * z.e;
    if (gap < -3 || gap > 1)
        return false;
    constexpr U64 n = 1ull << 26;
    return compare(x.m, z.m, (n - b) * (n - b), 17 - gap) >= 0 &&
           compare(x.m, z.m, (n + b) * (n + b), 17 - gap) <= 0;
}
} // namespace root_oracle
#undef ROOT_INLINE
