/* Linux/x86-64 AVX-512. Check compiled comparison filters on defined
 * words with an IEEE environment. Exception flags are not compared. */
#include "../../experiments/root/filters.h"
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define U32(x) __builtin_bit_cast(uint32_t, (x))
#define U64(x) __builtin_bit_cast(uint64_t, (x))
#define F32(x) __builtin_bit_cast(float, (uint32_t)(x))
#define F64(x) __builtin_bit_cast(double, (uint64_t)(x))
#define S32 UINT32_C(0x80000000)
#define S64 UINT64_C(0x8000000000000000)
#define I32 UINT32_C(0x7f800000)
#define I64 UINT64_C(0x7ff0000000000000)
#define RN (_MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC)
#define RD (_MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC)

enum { count = 16384, half = count/2 };
static _Alignas(64) float x32[count], y32[count], hi32[count];
static _Alignas(64) double x64[count], y64[count];
static _Alignas(64) uint8_t out[count+64], ref[count], expected[count];

static uint32_t sq32(float a) {
    __m128 x = _mm_set_ss(a);
    return U32(_mm_cvtss_f32(_mm_sqrt_round_ss(x, x, RN)));
}

static uint64_t sq64(double a) {
    __m128d x = _mm_set_sd(a);
    return U64(_mm_cvtsd_f64(_mm_sqrt_round_sd(x, x, RN)));
}

/* A valid square root can only be negative at -0. */
static int relation(uint64_t r, uint64_t y, uint64_t sign, uint64_t inf) {
    r &= sign - 1;
    if (r > inf || (y & (sign-1)) > inf) return 8;
    if (y == sign) y = 0;
    if (y >= sign) return 2;
    return r == y ? 1 : r > y ? 2 : 4;
}

static void fail(const char *name, uint64_t x, uint64_t y, size_t i,
                 uint8_t got, uint8_t want) {
    fprintf(stderr, "%s i=%zu x=%016" PRIx64 " y=%016" PRIx64 " got=%u expected=%u\n",
            name, i, x, y, got, want);
    exit(1);
}

#define CASE(w, name, mask, kind)                                              \
    { #name, mask, kind, stock_root##w##_##name, opt_root##w##_##name }
#define CASES(w, t, c)                                                         \
    static const struct {                                                       \
        const char *name; unsigned mask, kind; filter##w *stock, *opt;            \
    } cases##w[] = {                                                           \
        CASE(w, lt, 4, 0), CASE(w, gt, 2, 0), CASE(w, le, 5, 0), CASE(w, ge, 3, 0),\
        CASE(w, ult, 12, 0), CASE(w, ugt, 10, 0), CASE(w, ule, 13, 0), CASE(w, uge, 11, 0),\
        CASE(w, clt, 4, 1), CASE(w, cgt, 2, 1), CASE(w, rowlt, 4, 2), CASE(w, rowgt, 2, 2),\
        { "rd_lt", 4, 0, NULL, rd_root##w##_lt }, { "rd_gt", 2, 0, NULL, rd_root##w##_gt },\
        { "hoist_lt", 4, 2, NULL, hoist_root##w##_rowlt },                      \
        { "hoist_gt", 2, 2, NULL, hoist_root##w##_rowgt },                      \
    };                                                                          \
    static void check##w(size_t offset, size_t n) {                              \
        const t *x = x##w+offset, *y = y##w+offset;                              \
        for (size_t j = 0; j < sizeof cases##w / sizeof cases##w[0]; ++j) {      \
            const unsigned kind = cases##w[j].kind, mask = cases##w[j].mask;    \
            for (size_t i = 0; i < n; ++i) {                                   \
                uint64_t b = kind == 1 ? c : U##w(y[kind == 2 ? 0 : i]);        \
                expected[i] = (relation(sq##w(x[i]), b, S##w, I##w) & mask) != 0;\
            }                                                                   \
            for (int stock = 0; stock <= 1; ++stock) {                          \
                filter##w *fn = stock ? cases##w[j].stock : cases##w[j].opt;     \
                if (!fn) continue;                                               \
                memset(out, 0x55, n+64);                                        \
                fn(x, y, out+1, n);                                             \
                if (memcmp(expected, out+1, n)) {                                \
                    for (size_t i = 0; i < n; ++i) if (out[1+i] != expected[i]) {\
                        fprintf(stderr, "%s binary%d ", stock ? "stock" : "opt", w);\
                        fail(cases##w[j].name, U##w(x[i]),                       \
                             kind == 1 ? c : U##w(y[kind == 2 ? 0 : i]),         \
                             i, out[1+i], expected[i]);                          \
                    }                                                           \
                }                                                               \
                if (out[0] != 0x55) abort();                                    \
                for (size_t i = n+1; i < n+64; ++i) if (out[i] != 0x55) abort();\
            }                                                                   \
        }                                                                       \
    }

CASES(32, float, UINT32_C(0x3fc00001))
CASES(64, double, UINT64_C(0x3ff8000000000001))

static uint64_t random_word(void) {
    static uint64_t x = UINT64_C(0xa0761d6478bd642f);
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return x;
}

static void sample(void) {
    const uint32_t a[] = {
        0, S32, 1, S32+1, 0x007fffff, 0x00800000, 0x00800001, 0x1a3504f3,
        0x3f7fffff, 0x3f800000, 0x3f800001, 0x3fc00001, 0x40100001, 0xbf800000,
        I32-2, I32-1, I32, I32+1, S32+I32, S32+I32+1, 0x7fc00000, ~0u,
    };
    const uint64_t b[] = {
        0, S64, 1, S64+1, (1ull << 52)-1, 1ull << 52, (1ull << 52)+1, 0x1e60000000000000,
        0x3fefffffffffffff, 0x3ff0000000000000, 0x3ff0000000000001, 0x3ff8000000000001,
        0x4002000000000001, 0xbff0000000000000, I64-2, I64-1, I64, I64+1,
        S64+I64, S64+I64+1, 0x7ff8000000000000, ~0ull,
    };
    enum { edges = sizeof a / sizeof a[0] };
    _Static_assert(edges == sizeof b / sizeof b[0], "test dimensions");
    for (unsigned i = 0; i < edges*edges; ++i) {
        x32[i] = F32(a[i/edges]); y32[i] = F32(a[i%edges]);
        x64[i] = F64(b[i/edges]); y64[i] = F64(b[i%edges]);
    }
    check32(0, edges*edges);
    check64(0, edges*edges);
    for (size_t i = 0; i < edges; ++i) {
        for (size_t n = 0; n <= 65; ++n) {
            check32(i, n);
            check64(i, n);
        }
    }
    for (unsigned k = 0; k < 128; ++k) {
        for (unsigned i = 0; i < count; ++i) {
            uint64_t r = random_word(), s = random_word();
            int delta = (int)(s % 5) - 2;
            if (k < 32) {
                x32[i] = F32(r); y32[i] = F32(s);
                x64[i] = F64(r); y64[i] = F64(s);
            } else if (k < 64) {
                x32[i] = F32(r & (S32-1)); y32[i] = F32(sq32(x32[i]) + delta);
                x64[i] = F64(r & (S64-1)); y64[i] = F64(sq64(x64[i]) + delta);
            } else {
                /* Every exponent, near binade boundaries and at random
                 * mantissas. Probe both sides of the adjacent product. */
                uint32_t p = ((i % 255) << 23) | (k & 1 ? (r & 0x7fffff) : (r % 3));
                uint64_t q = ((uint64_t)(i % 2047) << 52) |
                             (k & 1 ? (r & ((1ull << 52)-1)) : (r % 3));
                x32[i] = F32(U32(F32(p)*F32(p+1)) + delta);
                x64[i] = F64(U64(F64(q)*F64(q+1)) + delta);
                y32[i] = F32(p + (s >> 63)); y64[i] = F64(q + (s >> 63));
            }
        }
        check32(0, count);
        check64(0, count);
    }
    printf("roots: %u bulk pairs per width, %u x %u edge grid, 22 offsets, lengths 0..65; "
           "stock and transformed 12 filters/width plus directed and hoisted LT,GT passed\n",
           128*count, edges, edges);
}

static void verify(const char *name, filter32 *fn, float *y, const uint8_t *want) {
    fn(x32, y, out, count);
    if (memcmp(out, want, count)) {
        for (size_t i = 0; i < count; ++i)
            if (out[i] != want[i]) fail(name, U32(x32[i]), U32(y[i]), i, out[i], want[i]);
    }
}

/* For every positive threshold y = i+1, test x = floor(i*y) and
 * nextUp(x). The same two x values straddle the upper cut for i.
 * Saturate the infinity product to lastFinite. */
static void boundaries(void) {
    memset(expected, 1, half);
    memset(expected+half, 0, half);
    memset(ref, 0, half);
    memset(ref+half, 1, half);
    for (uint32_t j = 0; j < I32; j += half) {
        for (unsigned i = 0; i < half; i += 16) {
            __m512i lo = _mm512_add_epi32(_mm512_set1_epi32(j+i),
                _mm512_setr_epi32(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15));
            __m512i one = _mm512_set1_epi32(1);
            __m512 a = _mm512_castsi512_ps(lo), b = _mm512_castsi512_ps(_mm512_add_epi32(lo, one));
            __m512i p = _mm512_castps_si512(_mm512_mul_round_ps(a, b, RD));
            p = _mm512_min_epu32(p, _mm512_set1_epi32(I32-1));
            _mm512_store_ps(y32+i, a); _mm512_store_ps(y32+half+i, a);
            _mm512_store_ps(hi32+i, b); _mm512_store_ps(hi32+half+i, b);
            _mm512_store_ps(x32+i, _mm512_castsi512_ps(p));
            _mm512_store_ps(x32+half+i, _mm512_castsi512_ps(_mm512_add_epi32(p, one)));
        }
        verify("stock_lt", stock_root32_lt, hi32, expected);
        verify("stock_gt", stock_root32_gt, y32, ref);
        verify("opt_lt", opt_root32_lt, hi32, expected);
        verify("opt_gt", opt_root32_gt, y32, ref);
        verify("rd_lt", rd_root32_lt, hi32, expected);
        verify("rd_gt", rd_root32_gt, y32, ref);
    }
    printf("roots: both sides of all %" PRIu32 " binary32 adjacent boundaries passed\n", I32);
}

static void all(void) {
    for (uint64_t j = 0; j < (1ull << 32); j += count) {
        for (unsigned i = 0; i < count; ++i) {
            uint32_t w = (uint32_t)(j+i) * 0x9e3779b9u + 0x0523abcdu;
            x32[i] = F32(w);
            y32[i] = F32(w < I32 ? sq32(x32[i]) + (i & 1) : w ^ 0xb888f1a9u);
        }
        for (unsigned c = 0; c < sizeof cases32/sizeof cases32[0]; ++c) {
            if (cases32[c].mask != 2 && cases32[c].mask != 4) continue;
            if (cases32[c].kind == 2 || !cases32[c].stock) continue;
            cases32[c].stock(x32, y32, ref, count);
            verify(cases32[c].name, cases32[c].opt, y32, ref);
        }
    }
    puts("roots: all 4294967296 binary32 radicands passed, constant and dynamic LT,GT");
}

static void controls(void) {
    /* Rounding the residual and doing an ordinary comparison admits -0.
     * Separate multiplication is wrong even with entirely normal inputs. */
    volatile uint32_t tiny = 1, y = 0x1a3504f3, x = 0x40100001, c = 0x3fc00001;
    float r = __builtin_fmaf(F32(y-1), F32(y), -F32(tiny));
    if (sq32(F32(tiny)) != y || U32(r) != S32 || !(r >= 0)) abort();
    if (sq32(F32(x)) != c || !(F32(x) < F32(c)*F32(c))) abort();
    puts("roots: reproduced -0 residual and rounded-square counterexamples");
}

int main(int argc, char **argv) {
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) return 2;
    if (argc == 1) { controls(); sample(); }
    else if (argc == 2 && !strcmp(argv[1], "--edges")) boundaries();
    else if (argc == 2 && !strcmp(argv[1], "--all")) all();
    else return 2;
    return 0;
}
