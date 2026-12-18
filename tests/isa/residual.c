/* Observe each multiply, both FMAs, the shifted bits, the comparisons and
 * the source division independently for a different threshold per lane. */
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>
#include "../llvm/divide_oracle.h"
#include "../../experiments/divide/plan.h"

#define TARGET __attribute__((target("fma"), noinline))
#define F32(x) __builtin_bit_cast(float, (uint32_t)(x))
#define F64(x) __builtin_bit_cast(double, (uint64_t)(x))

struct result {
    uint64_t up, down, residual, quotient;
    uint64_t shifted, mixed;
    int decision, second;
};

static TARGET struct result observe32(uint32_t x, uint32_t y, uint32_t c, struct div_plan p) {
    uint32_t b = y & 0x7fffffff;
    float a = F32(x ^ (y & 0x80000000));
    float up = a * F32(p.up), down = F32(b) * F32(p.down);
    float u = b < p.cut ? up : a, v = b < p.cut ? F32(b) : down;
    float z = __builtin_fmaf(-F32(p.m), v, u);
    uint32_t shifted = b - (p.k << 23);
    float h = __builtin_fmaf(-F32(b < p.cut ? p.m : c), F32(b), u);
    return (struct result){__builtin_bit_cast(uint32_t, up), __builtin_bit_cast(uint32_t, down),
                           __builtin_bit_cast(uint32_t, z),
                           __builtin_bit_cast(uint32_t, F32(x)/F32(y)),
                           shifted, __builtin_bit_cast(uint32_t, h),
                           z > v, h > F32(b < p.cut ? b : shifted)};
}

static TARGET struct result observe64(uint64_t x, uint64_t y, uint64_t c, struct div_plan p) {
    uint64_t b = y & (UINT64_MAX >> 1);
    double a = F64(x ^ (y ^ b));
    double up = a * F64(p.up), down = F64(b) * F64(p.down);
    double u = b < p.cut ? up : a, v = b < p.cut ? F64(b) : down;
    double z = __builtin_fma(-F64(p.m), v, u);
    uint64_t shifted = b - ((uint64_t)p.k << 52);
    double h = __builtin_fma(-F64(b < p.cut ? p.m : c), F64(b), u);
    return (struct result){__builtin_bit_cast(uint64_t, up), __builtin_bit_cast(uint64_t, down),
                           __builtin_bit_cast(uint64_t, z),
                           __builtin_bit_cast(uint64_t, F64(x)/F64(y)),
                           shifted, __builtin_bit_cast(uint64_t, h),
                           z > v, h > F64(b < p.cut ? b : shifted)};
}

int main(void) {
    if (!__builtin_cpu_supports("fma")) {
        puts("skip");
        return 0;
    }
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) return 2;
    uint64_t seed = UINT64_C(0xeda50d773588ee11);
    for (unsigned j = 0; j < 8192; ++j) {
        for (unsigned id = 2; id <= 3; ++id) {
            struct format f = formats[id];
            uint64_t n = UINT64_C(1) << f.frac, mask = 2*f.sign - 1;
            unsigned k = j % f.bias;
            uint64_t c = n*(f.bias+f.frac+1-k) + (draw(&seed) & (n-1));
            struct div_plan p;
            if (!(id == 2 ? plan32(c, &p) : plan64(c, &p)) || k != p.k) return 3;
            uint64_t x = draw(&seed) & mask, y = draw(&seed) & mask;
            if (j < 1024) {
                x = edge(f, j >> 5); y = edge(f, j);
            } else if (j >= 4096) {
                if (j >= 6144) y = (y & f.sign) | (p.cut + (y & 1023) - 512);
                x = (product(f, c, y) + (j % 3) - 1) & mask;
            }
            struct result r = id == 2 ? observe32(x, y, c, p) : observe64(x, y, c, p);
            uint64_t q = quotient(f, x, y);
            if ((q > c && q <= f.inf) != r.decision || r.decision != r.second) return 4;
            printf("%u %" PRIu64 " %" PRIu64 " %" PRIu64 " %u %" PRIu64 " %" PRIu64
                   " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64
                   " %" PRIu64 " %" PRIu64 " %" PRIu64 " %d %d\n",
                   f.width, x, y, c, k, p.m, p.up, p.down, p.cut,
                   r.up, r.down, r.residual, r.quotient, r.shifted, r.mixed, r.decision, r.second);
        }
    }
    return ferror(stdout);
}
