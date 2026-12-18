/* Compare quotient promotion, both cutoff implementations and the
 * widened midpoint product. No assumption about NaN payloads. */
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "../llvm/divide_oracle.h"
#include "../../experiments/divide/promote.h"

#define F(x) __builtin_bit_cast(float, (uint32_t)(x))
#define D(x) __builtin_bit_cast(double, (uint64_t)(x))
#define U(x) __builtin_bit_cast(uint64_t, (double)(x))

static int check(uint32_t x, uint32_t y, uint64_t u) {
    int ok = promote_range(u);
    uint32_t c = ok ? promote_floor(u) : 0;
    uint64_t mid = ok ? promote_mid(u) : 0;
    float q = F(x) / F(y);
    double w = q;
    double a = F(x ^ (y & 0x80000000)), b = F(y & 0x7fffffff);
    double r = ok ? b * D(mid) : 0;
    int stock = w > D(u);
    int wide = ok ? a > r : stock;
    int floor = ok ? q > F(c) : stock;
    int half = c == 0x3f000000 ? F(x ^ (y & 0x80000000)) * 2 > F(y & 0x7fffffff) : stock;
    uint32_t want = quotient(formats[2], x, y);
    if (ordered_gt(formats[3], extend32(want), u) != stock ||
        stock != floor || stock != wide || stock != half || (ok && mid != wide_mid(c))) {
        fprintf(stderr, "promote: x=%08x y=%08x u=%016" PRIx64 "\n", x, y, u);
        return 0;
    }
    printf("%u %u %" PRIu64 " %d %u %" PRIu64 " %u %" PRIu64 " %" PRIu64 " %d\n",
           x, y, u, ok, c, mid, __builtin_bit_cast(uint32_t, q), U(w), U(r), stock);
    return 1;
}

/* For every admitted binary32 floor word use real hardware promotion
 * to construct the first and last double in its interval. At overflow
 * the adjacent power of two is the virtual endpoint. */
static int sweep(void) {
    for (uint32_t c = 0x800000; c < 0x7f800000; ++c) {
        double lo = F(c);
        double hi = c == 0x7f7fffff ? 0x1p128 : (double)F(c+1);
        uint64_t a = U(lo), b = U(hi) - 1, m = U((lo + hi) * 0.5);
        if (!promote_range(a) || !promote_range(b) ||
            promote_floor(a) != c || promote_floor(b) != c ||
            promote_mid(a) != m || promote_mid(b) != m || wide_mid(c) != m) {
            fprintf(stderr, "promote interval %08x\n", c);
            return 1;
        }
    }
    puts("promote: 2130706432 positive normal intervals, both endpoints and midpoints matched");
    return 0;
}

int main(int argc, char **argv) {
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) return 2;
    if (argc == 2 && !strcmp(argv[1], "--all")) return sweep();
    if (argc != 1) return 2;
    const uint64_t special[] = {
        0, 1, UINT64_C(0x8000000000000000), UINT64_C(0xbfe0000000000000),
        UINT64_C(0x380fffffffffffff), UINT64_C(0x3810000000000000),
        UINT64_C(0x47efffffffffffff), UINT64_C(0x47f0000000000000),
        UINT64_C(0x3fe0000000000000), UINT64_C(0x3fe000001fffffff),
        UINT64_C(0x3fe0000020000000), UINT64_C(0x3fd3333333333333),
        UINT64_C(0x7ff0000000000000), UINT64_C(0xfff0000000000000),
        UINT64_C(0x7ff0000000000001), UINT64_C(0xfff8000000000001)
    };
    uint64_t state = UINT64_C(0x7294a7f209c615b3);
    for (unsigned i = 0; i < 16384; ++i) {
        uint32_t x = draw(&state), y = draw(&state);
        uint64_t u = draw(&state);
        if (i < 4096) {
            u = special[(i + (i>>5) + (i>>10)) % 16];
            x = edge(formats[2], i>>5);
            y = edge(formats[2], i);
        } else if (i < 12288) {
            uint32_t c = ((1 + i%254) << 23) | ((uint32_t)draw(&state) & 0x7fffff);
            if (!(i%11)) c = 0x3f000000;
            u = extend32(c) + (u & 0x1fffffff);
            if (i%5 == 0) u = extend32(c);
            if (i%5 == 1) u = extend32(c) + 0x1fffffff;
            if (i%7 == 0) y = 0x3f800000;
            x = (uint32_t)product(formats[2], y, c) + i%3 - 1;
        } else if (i == 12288) {
            x = 0x40400000; y = 0x41200000; u = U(0.3);
        }
        if (!check(x, y, u)) return 1;
    }
    return ferror(stdout);
}
