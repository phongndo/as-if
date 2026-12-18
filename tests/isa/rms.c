/* Check the independent integer and hardware paths at both sides of the
 * root, division and combined RMS cuts. No approximation or reciprocal. */
#include "../../experiments/rms/cut.h"

#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define F32(x) __builtin_bit_cast(float, (uint32_t)(x))
#define F64(x) __builtin_bit_cast(double, (uint64_t)(x))
#define U32(x) __builtin_bit_cast(uint32_t, (x))
#define U64(x) __builtin_bit_cast(uint64_t, (x))
#define NEXT(k, end) ((k) == (end) ? (k) : (k)+1)

static void mismatch(unsigned width, uint64_t db, uint64_t yb, uint64_t r,
                     uint64_t t, uint64_t k, const char *what) {
    fprintf(stderr, "binary%u: %s d=%016" PRIx64 " y=%016" PRIx64 " root=%016" PRIx64
            " div=%016" PRIx64 " rms=%016" PRIx64 "\n", width, what, db, yb, r, t, k);
    exit(1);
}

#define TEST(w, type, bits, sqrt)                                              \
static void check##w(bits db, bits yb, uint64_t random, int emit) {              \
    const struct rms_format f = rms##w;                                        \
    const type d = F##w(db), y = F##w(yb);                                     \
    const bits r = (bits)rms_root_cut(f, yb);                                  \
    const bits t = (bits)rms_div_cut(f, db, yb);                               \
    const bits k = (bits)rms_threshold(f, db, yb);                              \
    const bits rn = NEXT(r, f.inf), tn = NEXT(t, f.inf), kn = NEXT(k, f.inf);  \
    if (!(sqrt(F##w(r)) <= y) || (rn != r && !(sqrt(F##w(rn)) > y)))            \
        mismatch(w, db, yb, r, t, k, "root");                                  \
    if (!(F##w(t)/d <= y) || (tn != t && !(F##w(tn)/d > y)))                    \
        mismatch(w, db, yb, r, t, k, "division");                              \
    if (!(sqrt(F##w(k)/d) <= y) || (kn != k && !(sqrt(F##w(kn)/d) > y)))        \
        mismatch(w, db, yb, r, t, k, "composition");                           \
    if (emit) {                                                                \
        uint64_t xb = (random & 3) == 0 ? k : (random & 3) == 1 ? kn            \
                      : (random >> 1) % (f.inf+1);                             \
        type q = F##w(xb) / d;                                                 \
        printf("%u %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64  \
               " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",                     \
               w, (uint64_t)db, (uint64_t)yb, (uint64_t)r, (uint64_t)t,         \
               (uint64_t)k, xb, (uint64_t)U##w(q), (uint64_t)U##w(sqrt(q)));    \
    }                                                                          \
}

TEST(32, float, uint32_t, __builtin_sqrtf)
TEST(64, double, uint64_t, __builtin_sqrt)

static uint64_t next(void) {
    static uint64_t x = UINT64_C(0xe7037ed1a0b428db);
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return x;
}

static void samples(unsigned size, int emit) {
    const uint32_t a[] = {
        1, 2, 3, 0x007fffff, 0x00800000, 0x00800001, 0x3f000000, 0x3f7fffff,
        0x3f800000, 0x3f800001, U32(3.f), U32(320.f), U32(960.f), U32(16777216.f),
        0x7f7ffffe, 0x7f7fffff, 0, 0x7f800000, 0x1a3504f3, U32(.01f),
        0x3fc00001, 0x5f7fffff, 0x5f800000, U32(.001f),
    };
    const uint64_t b[] = {
        1, 2, 3, (1ull<<52)-1, 1ull<<52, (1ull<<52)+1, 0x3fe0000000000000,
        0x3fefffffffffffff, 0x3ff0000000000000, 0x3ff0000000000001, U64(3.),
        U64(320.), U64(960.), U64(16777217.), 0x7feffffffffffffe, 0x7fefffffffffffff,
        0, 0x7ff0000000000000, 0x1e60000000000000, U64(.01), 0x3ff8000000000001,
        0x5fefffffffffffff, 0x5ff0000000000000, U64(.001),
    };
    _Static_assert(sizeof a / sizeof a[0] == 24 && sizeof b / sizeof b[0] == 24, "sizes");
    for (unsigned i = 0; i < size; ++i) {
        uint64_t u = next(), v = next(), r = next();
        uint32_t d32 = (uint32_t)(u % (rms32.inf-1)) + 1;
        uint64_t d64 = u % (rms64.inf-1) + 1;
        uint32_t y32 = (uint32_t)(v % (rms32.inf+1));
        uint64_t y64 = v % (rms64.inf+1);
        if (i < 16*24) {
            d32 = a[i/24]; d64 = b[i/24];
            y32 = a[i%24]; y64 = b[i%24];
        } else if (i % 3 == 0) {
            unsigned n = 1 + (unsigned)(u % 0x7fffffff);
            d32 = U32((float)n); d64 = U64((double)n);
        } else if (i % 3 == 1) {
            y32 = (uint32_t)((i % 255) << 23) + (uint32_t)(v % 3);
            y64 = ((uint64_t)(i % 2047) << 52) + v % 3;
        }
        check32(d32, y32, r, emit);
        check64(d64, y64, r, emit);
    }
}

static void exhaustive(void) {
    /* 0x9e3779b9 is coprime to inf-1. Each positive finite binary32
     * divisor occurs once before repetition, paired with one threshold. */
    uint64_t end = rms32.inf;
    for (uint64_t y = 0; y <= end; ++y) {
        check32(U32(320.f), (uint32_t)y, 0, 0);
        uint32_t d = (uint32_t)((y * UINT64_C(0x9e3779b9) + 319) % (end-1)) + 1;
        check32(d, (uint32_t)y, 0, 0);
    }
    puts("RMS: all 2139095041 binary32 thresholds, d=320 and permuted positive divisors");
}

static void controls(void) {
    volatile float t = .01f, d = 320.f;
    const float x = F32(0x3d03126f);
    if (U32(t*t*d) != 0x3d03126e || !(__builtin_sqrtf(x/d) <= t) ||
        rms_threshold(rms32, U32(d), U32(t)) != U32(x)) abort();
    if (rms_threshold(rms32, U32(d), 0) != 160 || !(F32(160)/d == 0) ||
        !(F32(161)/d > 0)) abort();
    /* Halfway quotients at a subnormal step: exact ties alternate. */
    if (rms_div_cut(rms32, U32(2.f), 1) != 2 ||
        rms_div_cut(rms32, U32(2.f), 2) != 5) abort();
}

int main(int argc, char **argv) {
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) return 2;
    controls();
    if (argc == 1) samples(4096, 1);
    else if (argc == 2 && !strcmp(argv[1], "--all")) exhaustive();
    else if (argc == 2 && !strcmp(argv[1], "--bulk")) {
        samples(1u << 22, 0);
        puts("RMS: both edges of 4194304 root, division and combined cuts per width");
    } else return 2;
    return ferror(stdout);
}
