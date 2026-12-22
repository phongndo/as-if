// Handwritten forms of loops in tests/kernels/lin_rec_cases.c, the strongest
// that we know. HAND names each copy. AVX2, or AVX-512 with BW and VNNI.
// The running sums have no overlap test: input and output must be disjoint.
#include <immintrin.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#define ARGS const uint8_t *p, uint8_t *d, size_t n, uint64_t s

#ifdef __AVX512BW__
typedef __m512i V;
#define LOAD(x) _mm512_loadu_si512((const void *)(x))
#define STORE(x, v) _mm512_storeu_si512((void *)(x), v)
#define V_(f) _mm512_##f
#define SLIDE(x, k) _mm512_bslli_epi128(x, k)
#define ZERO _mm512_setzero_si512()
#define FIRST(v) _mm512_castsi512_si128(v)
#define WIDEN(x) _mm512_zextsi128_si512(x)
#define SAD(v) _mm512_sad_epu8(v, ZERO)
#define SUM32(v) (uint32_t)_mm512_reduce_add_epi32(v)
#define SUM64(v) (uint64_t)_mm512_reduce_add_epi64(v)
// l holds the last lane of each 128-bit quarter. Adds the quarters before.
#define CARRY(ADD) \
    V y = _mm512_maskz_shuffle_i64x2(0xcc, l, l, 0x80); \
    x = ADD(x, y); l = ADD(l, y); \
    y = _mm512_maskz_shuffle_i64x2(0xf0, l, l, 0x50); \
    x = ADD(x, y); l = ADD(l, y); \
    l = _mm512_shuffle_i64x2(l, l, 0xff);
#else
typedef __m256i V;
#define LOAD(x) _mm256_loadu_si256((const V *)(x))
#define STORE(x, v) _mm256_storeu_si256((V *)(x), v)
#define V_(f) _mm256_##f
#define SLIDE(x, k) _mm256_slli_si256(x, k)
#define ZERO _mm256_setzero_si256()
#define FIRST(v) _mm256_castsi256_si128(v)
#define WIDEN(x) _mm256_zextsi128_si256(x)
#define SAD(v) _mm256_sad_epu8(v, ZERO)
static uint64_t SUM64(V v) {
    __m128i x = _mm_add_epi64(_mm256_castsi256_si128(v), _mm256_extracti128_si256(v, 1));
    return (uint64_t)_mm_cvtsi128_si64(_mm_add_epi64(x, _mm_unpackhi_epi64(x, x)));
}
static uint32_t SUM32(V v) {
    __m128i x = _mm_add_epi32(_mm256_castsi256_si128(v), _mm256_extracti128_si256(v, 1));
    x = _mm_add_epi32(x, _mm_shuffle_epi32(x, 0x4e));
    return (uint32_t)_mm_cvtsi128_si32(_mm_add_epi32(x, _mm_shuffle_epi32(x, 0xb1)));
}
#define CARRY(ADD) \
    V y = _mm256_permute2x128_si256(l, l, 0x08); \
    x = ADD(x, y); l = ADD(l, y); \
    l = _mm256_permute4x64_epi64(l, 0xff);
#endif

// Running sums: partial sums in each 128-bit part, then across the parts.
#define SCAN(name, T, SET, ADD, SLIDES, LAST) \
    uint64_t HAND(name)(ARGS) { \
        enum { L = sizeof(V) / sizeof(T) }; \
        T t = (T)s; \
        size_t i = 0; \
        V c = SET; \
        for (; i + L <= n; i += L) { \
            V x = LOAD(p + i * sizeof t); \
            SLIDES \
            V l = LAST; \
            CARRY(ADD) \
            STORE(d + i * sizeof t, ADD(x, c)); \
            c = ADD(c, l); \
        } \
        if (i) t = (T)_mm_cvtsi128_si64(FIRST(c)); \
        for (; i < n; ++i) { \
            T x; \
            memcpy(&x, p + i * sizeof t, sizeof t); \
            t = (T)(t + x); \
            memcpy(d + i * sizeof t, &t, sizeof t); \
        } \
        return t; \
    }
#define A8 V_(add_epi8)
#define A16 V_(add_epi16)
#define A32 V_(add_epi32)
#define A64 V_(add_epi64)
SCAN(sum8, uint8_t, V_(set1_epi8)((char)t), A8,
     x = A8(x, SLIDE(x, 1)); x = A8(x, SLIDE(x, 2)); x = A8(x, SLIDE(x, 4)); x = A8(x, SLIDE(x, 8));,
     V_(shuffle_epi8)(x, V_(set1_epi8)(15)))
SCAN(sum16, uint16_t, V_(set1_epi16)((short)t), A16,
     x = A16(x, SLIDE(x, 2)); x = A16(x, SLIDE(x, 4)); x = A16(x, SLIDE(x, 8));,
     V_(shuffle_epi8)(x, V_(set1_epi16)(0x0f0e)))
SCAN(sum32, uint32_t, V_(set1_epi32)((int)t), A32,
     x = A32(x, SLIDE(x, 4)); x = A32(x, SLIDE(x, 8));, V_(shuffle_epi32)(x, 0xff))
#ifdef __AVX512BW__
SCAN(sum64, uint64_t, _mm512_set1_epi64((long long)t), A64, x = A64(x, SLIDE(x, 8));,
     _mm512_unpackhi_epi64(x, x))
#else
SCAN(sum64, uint64_t, _mm256_set1_epi64x((long long)t), A64, x = A64(x, SLIDE(x, 8));,
     _mm256_unpackhi_epi64(x, x))
#endif

// Adler sums mod 2^32, as zlib-ng does between its reductions mod 65521.
uint64_t HAND(adler)(ARGS) {
    enum { L = sizeof(V) };
    uint32_t x = s & 0xffff, y = s >> 16 & 0xffff;
    int8_t down[L];
    for (int i = 0; i < L; ++i) down[i] = (int8_t)(L - i);
    const V w = LOAD(down);
    V a = ZERO, b = ZERO, before = ZERO;
    size_t i = 0;
    (void)d;
    for (; i + L <= n; i += L) {
        V v = LOAD(p + i);
        before = A64(before, a);
        a = A64(a, SAD(v));
#ifdef __AVX512BW__
        b = _mm512_dpbusd_epi32(b, v, w);
#else
        b = A32(b, _mm256_madd_epi16(_mm256_maddubs_epi16(v, w), _mm256_set1_epi16(1)));
#endif
    }
    y += (uint32_t)i * x + (uint32_t)L * (uint32_t)SUM64(before) + SUM32(b);
    x += (uint32_t)SUM64(a);
    for (; i < n; ++i) { x += p[i]; y += x; }
    return x | (uint64_t)y << 32;
}

// h * 31 + byte. Four bytes become one word before the first wide multiplication.
enum { HASH = 256 };
static uint32_t hash_weight[HASH / 4], hash_power;
uint64_t HAND(poly31)(ARGS) {
    uint32_t h = (uint32_t)s;
    size_t i = 0;
    (void)d;
    for (; i + HASH <= n; i += HASH) {
        V sum = ZERO;
        for (size_t j = 0; j < HASH; j += sizeof(V)) {
            V v = V_(maddubs_epi16)(LOAD(p + i + j), V_(set1_epi16)(0x011f));
            v = V_(madd_epi16)(v, V_(set1_epi32)(0x000103c1));
            sum = A32(sum, V_(mullo_epi32)(v, LOAD(hash_weight + j / 4)));
        }
        h = h * hash_power + SUM32(sum);
    }
    for (; i < n; ++i) h = h * 31 + p[i];
    return h;
}

// SQLite's checksum of its write-ahead log. A pair of words (v, w) maps the state
// (x, y) to M (x, y) + (v, v + w) with M = [1 1; 1 2], so n pairs give two dot
// products with constant weights. Blocks of such products are in the benchmarks of
// https://github.com/amritk/nish (MIT) and in https://github.com/ironpark/xqlite
// (BSD-3). None of their code is here. They take two products for each vector.
//
// This takes one until the last chunks. By Cayley-Hamilton M^2m = T M^m - I, where T
// is the trace of M^m, since M has determinant 1. So a chunk of m pairs C counts the
// same as T C added to the next chunk and C taken from the one after that.
enum { LANES = sizeof(V) / 4, SHORT = 4, LONG = 6, TABLE = 3 * LONG * LANES };
static uint32_t one[TABLE] __attribute__((aligned(64))), two[TABLE] __attribute__((aligned(64)));
static uint32_t trace[LONG + 1]; // of a chunk of so many vectors

__attribute__((constructor)) static void tables(void) {
    uint32_t h = 1;
    for (int i = HASH / 4; i-- > 0; h *= 31 * 31 * 31 * 31u) hash_weight[i] = h;
    hash_power = h;
    // [a b; b c] is M^e. The weights of a pair with e pairs after it.
    uint32_t a = 1, b = 0, c = 1;
    for (int e = 0; e < TABLE / 2; ++e) {
        int j = TABLE - 2 - 2 * e;
        if (2 * e % LANES == 0 && 2 * e / LANES <= LONG) trace[2 * e / LANES] = a + c;
        one[j] = a + b, one[j + 1] = b, two[j] = b + c, two[j + 1] = c;
        uint32_t m = a + b, o = b + c;
        a = m, b = o, c += o;
    }
}

#define WORDS(k) LOAD(p + 4 * (k))
#define WEIGH(v, k) \
    V z = v; \
    a = A32(a, V_(mullo_epi32)(z, LOAD(one + TABLE - n + (k)))); \
    b = A32(b, V_(mullo_epi32)(z, LOAD(two + TABLE - n + (k))));
#define EACH_CHAIN for (size_t k = 0; k < chains; ++k)
// Folds the chunk u into the next one, at k = at, and w, the one before u, too. The
// result is in w. Two such steps swap u and w and copy nothing, so that six chains and
// t fit the 16 registers of AVX2. One spilled chain doubled the time.
#define FOLD(u, w, at) \
    EACH_CHAIN w[k] = A32(V_(sub_epi32)(WORDS((at) + k * LANES), w[k]), V_(mullo_epi32)(u[k], t));

// n words, at least three chunks of `chains` vectors. The state counts the same as x + y
// and y added to the first two words, and so it does in the other branch below.
static inline __attribute__((always_inline)) uint64_t folded(const uint8_t *p, size_t n, V state,
                                                             size_t chains) {
    const size_t chunk = chains * LANES;
    const V t = V_(set1_epi32)((int)trace[chains]);
    V u[LONG], w[LONG], a = ZERO, b = ZERO;
    EACH_CHAIN u[k] = WORDS(k * LANES), w[k] = ZERO;
    u[0] = A32(u[0], state);
    p += 4 * chunk, n -= chunk;
    if (n / chunk % 2) {
        FOLD(u, w, 0)
        EACH_CHAIN {
            V z = u[k];
            u[k] = w[k], w[k] = z;
        }
        p += 4 * chunk, n -= chunk;
    }
    for (; n >= 4 * chunk; p += 8 * chunk, n -= 2 * chunk) {
        FOLD(u, w, 0)
        FOLD(w, u, chunk)
    }
    // Two chunks and less than a third are left.
    FOLD(u, w, 0)
    EACH_CHAIN { WEIGH(w[k], k * LANES) }
    EACH_CHAIN { WEIGH(V_(sub_epi32)(WORDS(chunk + k * LANES), u[k]), chunk + k * LANES) }
    for (size_t k = 2 * chunk; k < n; k += LANES) { WEIGH(WORDS(k), k) }
    return SUM32(a) | (uint64_t)SUM32(b) << 32;
}

uint64_t HAND(wal)(ARGS) {
    uint32_t x = (uint32_t)s, y = (uint32_t)(s >> 32);
    (void)d;
    n &= ~(size_t)1;
    for (; n % LANES; n -= 2, p += 8) {
        uint32_t v[2];
        memcpy(v, p, 8);
        x += v[0] + y;
        y += v[1] + x;
    }
    if (!n) return x | (uint64_t)y << 32;
    V state = WIDEN(_mm_cvtsi64_si128((long long)((x + y) | (uint64_t)y << 32)));
    if (n >= 32 * LANES) return folded(p, n, state, LONG);
    if (n >= 3 * SHORT * LANES) return folded(p, n, state, SHORT);
    V a = ZERO, b = ZERO;
    for (size_t k = 0; k < n; k += LANES) {
        WEIGH(A32(WORDS(k), state), k)
        state = ZERO;
    }
    return SUM32(a) | (uint64_t)SUM32(b) << 32;
}

// The same in place of SQLite's own function.
void HAND(wal_checksum)(int native, uint8_t *a, int bytes, const uint32_t *in, uint32_t *out) {
    uint64_t s = in ? in[0] | (uint64_t)in[1] << 32 : 0;
    if (native) {
        s = HAND(wal)(a, 0, (size_t)bytes / 4, s);
        out[0] = (uint32_t)s, out[1] = (uint32_t)(s >> 32);
        return;
    }
    uint32_t x = (uint32_t)s, y = (uint32_t)(s >> 32), v[2];
    for (int i = 0; i < bytes; i += 8) {
        memcpy(v, a + i, 8);
        x += __builtin_bswap32(v[0]) + y;
        y += __builtin_bswap32(v[1]) + x;
    }
    out[0] = x, out[1] = y;
}
