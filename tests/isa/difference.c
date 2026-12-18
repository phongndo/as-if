/* Check signed RN(x / RN(y-x)) comparisons, including the sign of the
 * exact cancellation zero. Observe the intermediate instructions too. */
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "../llvm/difference_cases.h"

#define F(x) __builtin_bit_cast(float, (uint32_t)(x))
#define U(x) __builtin_bit_cast(uint32_t, (float)(x))
#define D(x) __builtin_bit_cast(double, (uint64_t)(x))
#define W(x) __builtin_bit_cast(uint64_t, (double)(x))
#define TARGET __attribute__((target("fma"), noinline))

static int same(struct format f, uint64_t x, uint64_t y) {
    return x == y || ((x & (f.sign-1)) > f.inf && (y & (f.sign-1)) > f.inf);
}

static TARGET int test(unsigned k, uint64_t u, uint64_t v, int emit) {
    struct format f = formats[k];
    uint64_t d, q, a, b;
    int sign, half, one, fused3, fused2;
    if (k == 2) {
        float x = F(u), y = F(v);
        float den = y-x, div = x/den;
        float z3 = __builtin_fmaf(3,x,-y), z2 = __builtin_fmaf(2,x,-y);
        d = U(den); q = U(div); a = U(z3); b = U(z2);
        sign = x > y;
        half = div > 0.5f; one = div > 1;
        fused3 = (sign ? -z3 : z3) > 0;
        fused2 = (sign ? -z2 : z2) > 0;
    } else {
        double x = D(u), y = D(v);
        double den = y-x, div = x/den;
        double z3 = __builtin_fma(3,x,-y), z2 = __builtin_fma(2,x,-y);
        d = W(den); q = W(div); a = W(z3); b = W(z2);
        sign = x > y;
        half = div > 0.5; one = div > 1;
        fused3 = (sign ? -z3 : z3) > 0;
        fused2 = (sign ? -z2 : z2) > 0;
    }
    uint64_t diff = subtract(f, v, u), ref = quotient(f, u, diff);
    if (!same(f, d, diff) || !same(f, q, ref) || sign != ordered_gt(f, u, v) ||
        half != ordered_gt(f, ref, (uint64_t)(f.bias-1) << f.frac) ||
        one != ordered_gt(f, ref, (uint64_t)f.bias << f.frac) ||
        half != fused3 || one != fused2) {
        fprintf(stderr, "difference%u: x=%016" PRIx64 " y=%016" PRIx64
                " d=%016" PRIx64 " want=%016" PRIx64 " q=%016" PRIx64
                " want=%016" PRIx64 "\n",f.width,u,v,d,diff,q,ref);
        return 0;
    }
    if (emit) printf("%u %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64
                     " %" PRIu64 " %" PRIu64 " %d %d %d\n",
                     f.width,u,v,d,q,a,b,sign,half,one);
    return 1;
}

/* Binary64 represents both integer multiples exactly here. Check all
 * binary32 numerator words at equality, a permutation of y words, and
 * the last magnitude strictly below and the first at/above 2x and 3x.
 * For zero use zero and the least subnormal. For nonfinite x use the
 * largest finite value and infinity. Keep x's sign on the four probes. */
static TARGET int sweep(void) {
    uint32_t u = 0;
    uint64_t half_hits = 0, one_hits = 0;
    do {
        float x = F(u);
        uint32_t probes[6] = {u, u*UINT32_C(0x9e3779b9) + UINT32_C(0x15489563)};
        for (unsigned k = 2; k <= 3; ++k) {
            double exact = k * (double)F(u & 0x7fffffff);
            float centre = (float)exact;
            uint32_t lo = (u & 0x7fffffff) >= 0x7f800000 ? 0x7f7fffff :
                          U(centre) - (exact > 0 && centre >= exact);
            probes[2*k-2] = lo | (u & 0x80000000);
            probes[2*k-1] = (lo+1) | (u & 0x80000000);
        }
        for (unsigned j = 0; j < 6; ++j) {
            float y = F(probes[j]);
            float q = x / (y-x);
            float z3 = __builtin_fmaf(3,x,-y), z2 = __builtin_fmaf(2,x,-y);
            int half = (x > y ? -z3 : z3) > 0;
            int one = (x > y ? -z2 : z2) > 0;
            int pos = x > 0 && x <= y, neg = x < 0 && y < x;
            if (half != (q > 0.5f) || one != (q > 1) ||
                half != ((pos && y < 3.0*x) || (neg && y > 3.0*x)) ||
                one != ((pos && y < 2.0*x) || (neg && y > 2.0*x))) {
                fprintf(stderr, "difference32: x=%08x y=%08x probe=%u\n", u, probes[j], j);
                return 1;
            }
            half_hits += half;
            one_hits += one;
        }
    } while (++u);
    printf("difference: 4294967296 binary32 x words x six y probes, "
           "%" PRIu64 " half hits and %" PRIu64 " one hits\n", half_hits, one_hits);
    return !half_hits || !one_hits;
}

int main(int argc, char **argv) {
    if (!__builtin_cpu_supports("fma")) {
        puts("skip");
        return argc != 1;
    }
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) return 2;
    if (argc == 2 && !strcmp(argv[1], "--all")) return sweep();
    if (argc != 1) return 2;
    for (unsigned k = 2; k <= 3; ++k) {
        uint64_t seed = UINT64_C(0xdfe7b4a601cc79bf);
        for (unsigned j = 0; j < 1048576; ++j) {
            uint64_t x, y;
            difference_pair(formats[k], &seed, j, &x, &y);
            if (!test(k, x, y, j < 8192)) return 1;
        }
    }
    return 0;
}
