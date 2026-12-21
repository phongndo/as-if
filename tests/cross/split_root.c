/* Count RN(1/RN(sqrt x)) - RN(1/sqrt x) in output steps.
 * Positive finite binary32 inputs only. No floating operations, library
 * approximation, or candidate supplied by the device. See docs/rsqrt-cr.md. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef unsigned __int128 u128;
enum { P = 1u << 23 };
typedef struct { uint64_t lower, same, higher; } Counts;

static uint64_t near(uint64_t a, u128 lhs, u128 rhs) {
    return a + (lhs > rhs || (lhs == rhs && (a & 1)));
}

/* Nearest integer to sqrt(n/d). Floor(sqrt(n/d)) equals the integer
 * square root of floor(n/d). Newton iteration starts at an upper bound. */
static uint64_t rounded_root(u128 n, uint64_t d) {
    const uint64_t q = n / d;
    if (q < (uint64_t)P*P || q > 4*(uint64_t)P*P) abort();
    uint64_t a = 2*P;
    while (a*a > q) a = (a + q/a) / 2;
    if ((a+1)*(a+1) <= q) abort();
    return near(a, 4*n, (u128)d * (2*a+1) * (2*a+1));
}

/* Scaled x = t/P lies in [1,4). Square root is in [1,2) and both
 * reciprocals in (1/2,1], so the output grid spacing is 1/(2P). */
static void test(Counts *count, uint32_t t) {
    if (t < P || t >= 4*P) abort();
    const uint64_t a = rounded_root((uint64_t)t*P, 1);
    const uint64_t num = 2*(uint64_t)P*P;
    const uint64_t split = near(num/a, 2*num, (2*(num/a)+1)*a);
    const uint64_t direct = rounded_root((u128)4*P*P*P, t);
    if (split + 1 == direct) ++count->lower;
    else if (split == direct) ++count->same;
    else if (direct + 1 == split) ++count->higher;
    else abort();
}

static void accumulate(Counts *z, Counts a) {
    z->lower += a.lower;
    z->same += a.same;
    z->higher += a.higher;
}

static void show(const char *what, Counts c) {
    printf("%s lower=%" PRIu64 " same=%" PRIu64 " higher=%" PRIu64
           " diff=%" PRIu64 "\n", what, c.lower, c.same, c.higher, c.lower+c.higher);
}

/* Independent enumeration by output boundary, without a root operation.
 * Every input at which the decisions differ crosses exactly one boundary.
 * See the adjacent-word proof in docs/rsqrt-cr.md. */
static void crossings(Counts expected) {
    uint64_t widths[3] = {0}, lower = 0, higher = 0;
    for (uint64_t n = P; n < 2*P; ++n) {
        uint64_t h = 2*n+1, b = (UINT64_C(1)<<48)/h;
        uint64_t r = ((2*b+1)*(2*b+1)) >> 25;
        uint64_t c = ((u128)1<<73)/(h*h);
        uint64_t lo = r < c ? r : c, hi = r < c ? c : r;
        if (hi-lo > 2 || lo < P || hi >= 4*P) abort();
        ++widths[hi-lo];
        for (uint64_t t = lo+1; t <= hi; ++t) {
            if (t >= 2*P && (t&1)) continue;
            unsigned multiplicity = 127;
            for (uint64_t k = t; k%4 == 0; k /= 4) ++multiplicity;
            if (r > c) higher += multiplicity;
            else lower += multiplicity;
        }
    }
    printf("threshold widths 0=%" PRIu64 " 1=%" PRIu64 " 2=%" PRIu64
           " lower=%" PRIu64 " higher=%" PRIu64 "\n",
           widths[0], widths[1], widths[2], lower, higher);
    if (lower != expected.lower || higher != expected.higher) abort();
}

int main(void) {
    Counts bin[3] = {{0}}, all = {0};
    for (uint32_t i = 0; i < P; ++i) {
        test(&bin[1], P + i);
        test(&bin[2], 2*(P + i));
        if (!i) continue;
        /* x = i*2^-149 = 4^k * (t/2^23), so shift i by an even count. */
        uint32_t t = i;
        while (t < P) t *= 4;
        test(&bin[0], t);
    }
    show("subnormal", bin[0]);
    show("[1,2)", bin[1]);
    show("[2,4)", bin[2]);
    for (unsigned chunk = 0; chunk < 8; ++chunk) {
        Counts c = {0};
        for (unsigned e = 32*chunk; e < 32*(chunk+1) && e < 255; ++e)
            accumulate(&c, bin[e ? 1 + (1 - (e & 1)) : 0]);
        if (c.lower+c.same+c.higher != (1u<<28) - (chunk==0) - P*(chunk==7)) abort();
        printf("base=%08x ", chunk << 28);
        show("finite", c);
        accumulate(&all, c);
    }
    show("all-positive-finite", all);
    crossings(all);
    if (all.lower+all.same+all.higher != 0x7f7fffffu) return 1;
    return 0;
}
