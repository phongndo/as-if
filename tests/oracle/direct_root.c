/* Exact replay of the direct inverse-root correction. All positive
 * binary32 x in [1,4), with multiple corrected estimates per x. No
 * floating-point operations, intrinsics or calls to the candidate.
 *
 * The grids below are chosen independently for each stage. The sign
 * of a directed rounding matters for the negative residuals. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

typedef __int128 I;
typedef __uint128_t U;
enum { N = 1 << 23, J = 2 * N, ONE = 0x3f800000u };

static void require(int ok, const char *why) {
    if (!ok) {
        fprintf(stderr, "direct root: %s\n", why);
        exit(1);
    }
}

static unsigned length(U n) {
    uint64_t hi = (uint64_t)(n >> 64);
    if (hi)
        return 128u - __builtin_clzll(hi);
    return n ? 64u - __builtin_clzll((uint64_t)n) : 0;
}

// The real value is an integer times a separately tracked power of two.
// No overflow or underflow is possible in the reduced problem.
static I round24(I v, int upward) {
    U n = v < 0 ? (U)-v : (U)v;
    unsigned bits = length(n);
    if (bits <= 24)
        return v;
    unsigned shift = bits - 24;
    U step = (U)1 << shift, rem = n & (step - 1);
    U trunc = n - rem;
    int bump = upward ? (v > 0 && rem != 0) : (rem > step / 2 || (rem == step / 2 && (n & step)));
    I rounded = (I)(trunc + (bump ? step : 0));
    return v < 0 ? -rounded : rounded;
}

static I rn(I v) { return round24(v, 0); }

static U product(uint32_t a, uint32_t m) { return (U)m * m * a; }

// x=A 2^-23, y=Y 2^-25. Answer words near the endpoints may be
// in the neighboring binades. The low part of the square must fit
// in binary32, even where the stored product changes binade.
static uint32_t correction(uint32_t A, uint32_t y, int mode) {
    unsigned exp = y >> 23;
    require(exp >= 125 && exp <= 127, "estimate binade");
    I Y = (I)(N + y % N) << (exp - 125);
    I S = rn(Y * Y), E = Y * Y - S; // units 2^-50
    require(E == rn(E), "inexact square residual");
    I T = rn(((I)1 << 73) - A * S); // units 2^-74
    I R = rn(T - A * E);
    require(-((I)7 << 50) < R && R < ((I)7 << 50), "residual range");
    // 7*2^124 + 49*2^100 < 2^127. The final numerator fits in 125 bits.
    I shifted = R * ((I)1 << 74); // units 2^-148
    I V = mode < 0 ? shifted : round24(shifted + R * R, mode);
    // Even for R=-1 a nonzero result has magnitude >=2^-75.
    require(!(V % ((I)1 << 50)), "lost low correction bits");
    I Z = rn(Y * (((I)1 << 98) + V / ((I)1 << 50))); // units 2^-123
    require(Z > 0, "invalid correction");
    unsigned k = length((U)Z) - 1;
    require(121 <= k && k <= 123, "output binade");
    return ((k + 4) << 23) + ((uint32_t)(Z >> (k - 23)) - N);
}

static void controls(void) {
    I p = (I)1 << 34;
    require(rn(p + 1024) == p && rn(p + 3072) == p + 4096 && rn(-p - 1024) == -p &&
                round24(p + 1, 1) == p + 2048 && round24(-p - 1, 1) == -p && round24(-p, 1) == -p,
            "RNE/RU integer controls");
    // The low result at the power-of-four seam requires a positive bump.
    uint32_t A = 4 * N - 4;
    require(correction(A, 0x3f000000u, -1) == 0x3f000000u &&
                correction(A, 0x3f000000u, 0) == 0x3f000000u &&
                correction(A, 0x3f000000u, 1) == 0x3f000001u,
            "wrong seam behavior");
}

int main(void) {
    controls();
    const U target = (U)1 << 73;
    uint32_t q = J;
    uint64_t seen = 0, tested = 0;
    uint64_t misses[5] = {0};
    for (uint32_t k = 0; k < J; k++) {
        // [2,4) contains only even A. q decreases monotonically as x
        // increases. Both midpoint tests are strict since 2q±1 is odd >1.
        uint32_t A = k < N ? N + k : k * 2;
        while (q > N && product(A, 2 * q - 1) > target)
            --q;
        require(product(A, 2 * q - 1) < target && product(A, 2 * q + 1) > target,
                "lost bracketing midpoints");
        uint32_t ref = 0x3e800000u + q;
        for (uint32_t i = 0; i < 5; ++i) {
            uint32_t y = ref - 2 + i, got = correction(A, y, 1);
            if (got != ref) {
                if (misses[i]++ < 8)
                    printf("x=%08x y=%08x got=%08x want=%08x offset=%d\n", ONE + k, y, got, ref,
                           (int)i - 2);
            }
            ++tested;
        }
        ++seen;
    }
    require(seen == J && tested == (uint64_t)5 * J && q == N, "partial enumeration");
    printf("direct correction inputs=%" PRIu64 " errors[-2..2]=%" PRIu64 ",%" PRIu64 ",%" PRIu64
           ",%" PRIu64 ",%" PRIu64 "\n",
           seen, misses[0], misses[1], misses[2], misses[3], misses[4]);
    return misses[0] || misses[1] || misses[2] || misses[3] || misses[4] != 3;
}
