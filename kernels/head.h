#ifndef ASIF_HEAD_H
#define ASIF_HEAD_H

/* Exact greedy projection, not a logit approximation API. Inputs are
 * finite BF16 multiples of 2^-48, |weight| <= 1 and |activation| <= 128.
 * Scores are signed integers in units of 2^-96. Ties choose the least
 * row number. A zero status rejects an input outside the contract.
 *
 * Keep the raw matrix and its packed representation together and
 * immutable. Callers own all buffers, which must not overlap. There is
 * no loading of unchecked metadata from a cache or external file. */
#include <stddef.h>
#include <stdint.h>

#if defined(__AVX512BW__) && !defined(ASIF_HEAD_PORTABLE)
#include <immintrin.h>
#endif

enum { HEAD_MAX_COLS = 4096 };

typedef __int128 HeadScore;
typedef unsigned __int128 HeadSquare;

typedef struct {
    uint64_t scale;
    uint64_t reconstruction;
    uint64_t residual;
} HeadRow;

typedef struct {
    int64_t x[HEAD_MAX_COLS];
    int16_t code[HEAD_MAX_COLS];
    uint64_t scale;
    uint64_t norm;
    uint64_t residual;
} HeadQuery;

typedef struct {
    size_t seed, winner, visited;
    HeadScore score;
} HeadChoice;

static inline int head_decode(uint16_t word, unsigned limit, int64_t *out) {
    unsigned a = word & 32767u, e = a >> 7;
    if (!a) { *out = 0; return 1; }
    if (a > limit || e < 79) return 0;
    int64_t m = 128 + (a & 127u);
    if (e < 86) {
        unsigned shift = 86 - e;
        if (m & ((1 << shift) - 1)) return 0;
        m >>= shift;
    } else {
        m <<= e - 86; /* callers limit e to 134 */
    }
    *out = (word >> 15) ? -m : m;
    return 1;
}

static inline int64_t head_abs(int64_t x) { return x < 0 ? -x : x; }

static inline HeadSquare head_square(int64_t x) {
    return (HeadSquare)((HeadScore)x * x);
}

/* Each vector norm is <= 2^62. Return the least integer upper bound. */
static inline uint64_t head_ceil_root(HeadSquare a) {
    uint64_t l = 0, h = UINT64_C(1) << 62;
    while (l < h) {
        uint64_t m = l + (h - l) / 2;
        if ((HeadSquare)m * m < a) l = m + 1;
        else h = m;
    }
    return l;
}

static inline int head_unpack(const uint16_t *words, size_t n, unsigned limit,
                             int64_t *out, uint64_t *peak) {
    if (!n || n > HEAD_MAX_COLS) return 0;
    int64_t high = 0;
    for (size_t j = 0; j < n; ++j) {
        if (!head_decode(words[j], limit, out + j)) return 0;
        int64_t m = head_abs(out[j]);
        if (m > high) high = m;
    }
    *peak = (uint64_t)high;
    return 1;
}

/* The guard uses the actual residual, so ties and clipping in this
 * heuristic have no bearing on the exact choice. */
static inline int head_quant(int64_t x, uint64_t step, int lo, int hi) {
    int m = (int)(((uint64_t)head_abs(x) + step / 2) / step);
    if (x < 0) m = -m;
    return m < lo ? lo : m > hi ? hi : m;
}

static inline int head_pack(const uint16_t *w, size_t n, int8_t *u, HeadRow *row) {
    uint64_t peak;
    int64_t x[HEAD_MAX_COLS];
    if (!head_unpack(w, n, 0x3f80, x, &peak)) return 0;
    uint64_t s = peak ? (peak + 127) / 128 : 1;
    HeadSquare norm = 0, err = 0;
    for (size_t j = 0; j < n; ++j) {
        u[j] = (int8_t)head_quant(x[j], s, -128, 127);
        int64_t z = (int64_t)s * u[j];
        norm += head_square(z);
        err += head_square(x[j] - z);
    }
    *row = (HeadRow){s, head_ceil_root(norm), head_ceil_root(err)};
    return 1;
}

static inline int head_query(const uint16_t *input, size_t n, HeadQuery *q) {
    uint64_t peak;
    if (!head_unpack(input, n, 0x4300, q->x, &peak)) return 0;
    q->scale = peak ? (peak + 32767) / 32768 : 1;
    HeadSquare norm = 0, err = 0;
    for (size_t j = 0; j < n; ++j) {
        q->code[j] = (int16_t)head_quant(q->x[j], q->scale, -32767, 32767);
        int64_t z = (int64_t)q->scale * q->code[j];
        norm += head_square(q->x[j]);
        err += head_square(q->x[j] - z);
    }
    q->norm = head_ceil_root(norm);
    q->residual = head_ceil_root(err);
    return 1;
}

static inline int64_t head_inner(const int8_t *u, const int16_t *v, size_t n) {
    size_t j = 0;
    int64_t total = 0;
#if defined(__AVX512BW__) && !defined(ASIF_HEAD_PORTABLE)
    /* At most 256 products of magnitude <2^22 per signed 32-bit lane.
     * Widen before the horizontal sum, which can exceed 2^31. */
    __m512i part = _mm512_setzero_si512();
    for (; j + 32 <= n; j += 32) {
        __m512i a = _mm512_cvtepi8_epi16(_mm256_loadu_si256((const __m256i *)(u+j)));
        __m512i b = _mm512_loadu_si512(v+j);
#if defined(__AVX512VNNI__)
        part = _mm512_dpwssd_epi32(part, a, b);
#else
        part = _mm512_add_epi32(part, _mm512_madd_epi16(a,b));
#endif
    }
    int32_t lanes[16];
    _mm512_storeu_si512(lanes, part);
    for (size_t k = 0; k < 16; ++k) total += lanes[k];
#endif
    for (; j < n; ++j) total += (int32_t)u[j] * v[j];
    return total;
}

static inline HeadScore head_estimate(HeadRow row, const int8_t *code,
                                      const HeadQuery *q, size_t n) {
    return (HeadScore)head_inner(code, q->code, n) * row.scale * q->scale;
}

static inline HeadScore head_radius(HeadRow row, const HeadQuery *q) {
    return (HeadScore)row.residual * q->norm + (HeadScore)row.reconstruction * q->residual;
}

static inline int head_exact(const uint16_t *w, size_t n,
                             const HeadQuery *q, HeadScore *out) {
    HeadScore score = 0;
    for (size_t j = 0; j < n; ++j) {
        int64_t z;
        if (!head_decode(w[j], 0x3f80, &z)) return 0;
        score += (HeadScore)z * q->x[j];
    }
    *out = score;
    return 1;
}

static inline int head_better(HeadScore v, size_t i, HeadScore best, size_t winner) {
    return v > best || (v == best && i < winner);
}

/* raw, u are row-major [rows,n]. Each (info[i],u[i,:]) must be the
 * successful head_pack of raw[i,:]. upper has room for rows scores.
 * q must have been prepared by head_query at the same width.
 * Arithmetic in units of 2^-48 gives bounds 2^48 on |sU| and 2^55
 * on |tV|. Norm squares fit in 2^124, absolute scores in 2^115
 * and radii in 2^117, including the ceiling of each norm. */
static inline int head_choose(const uint16_t *raw, const int8_t *u, const HeadRow *info,
                              size_t rows, size_t n, const HeadQuery *q,
                              HeadScore *upper, HeadChoice *out) {
    if (!rows || !n || n > HEAD_MAX_COLS || rows > SIZE_MAX / n) return 0;
    size_t seed = 0;
    HeadScore peak = 0;
    for (size_t i = 0; i < rows; ++i) {
        HeadScore y = head_estimate(info[i], u + i*n, q, n);
        if (!i || y > peak) { seed = i; peak = y; }
        upper[i] = y + head_radius(info[i], q);
    }
    HeadScore best;
    if (!head_exact(raw + seed*n, n, q, &best)) return 0;
    size_t winner = seed, visited = 1;
    for (size_t i = 0; i < rows; ++i) {
        if (i == seed || !head_better(upper[i], i, best, winner)) continue;
        HeadScore score;
        if (!head_exact(raw + i*n, n, q, &score)) return 0;
        ++visited;
        if (head_better(score, i, best, winner)) { winner = i; best = score; }
    }
    *out = (HeadChoice){seed, winner, visited, best};
    return 1;
}
#endif
