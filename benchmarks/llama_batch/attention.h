// Flash attention with one order of additions, see one_order.h. Included by ops.cpp.
//
// For one query q, with the cells k of its list in order:
//
//   score[k]  = sum of 16 lanes, lane j = fma chain over b of q[16b + j] * K[k][16b + j], from +0
//   score[k]  = fma(score[k], scale, mask[k]), or -inf where the mask is -inf
//   top       = largest score
//   weight[k] = exp(score[k] - top)
//   total     = sum of round(weight[k] * 2^40) in 64-bit integers
//   sum[d]    = fma chain over k of weight[k] * V[k][d], from +0
//   out[d]    = (sum[d] + 0) * (1 / total)
//
// The sum of the lanes is ((l0 + l2) + (l1 + l3)) for each four lanes, then (P0 + P1) + (P2 + P3).
// A hidden cell has the score -inf and the weight +0. It can only turn a sum of -0 into +0, and
// the "+ 0" of the last line removes that difference. So holes, padding and tiles do not matter.
// AsIf/Optimizations/BatchOrder.lean proves this for any step function.
//
// Write a product that feeds a sum as an explicit fused operation. GCC may fuse _mm512_mul_ps and
// _mm512_add_ps on its own, and differently in two copies of the same code.
#pragma once

#include "one_order.h"

#include <immintrin.h>
#include <math.h>
#include <stdint.h>
#include <string.h>

#include <atomic>

#if defined(__clang__)
#define ONE_ORDER_UNROLL _Pragma("clang loop unroll(full)")
#else
#define ONE_ORDER_UNROLL _Pragma("GCC unroll 64")
#endif
#define ONE_ORDER_INLINE static inline __attribute__((always_inline))

namespace one_order {

constexpr int TILE = 64; // cells per tile

template <bool HALF> ONE_ORDER_INLINE __m512 load16(const char * row, int64_t i) {
    return HALF ? _mm512_cvtph_ps(_mm256_loadu_si256((const __m256i *) ((const uint16_t *) row + i)))
                : _mm512_loadu_ps((const float *) row + i);
}

// ---------------------------------------------------------------- scores: the dot-product kernel

ONE_ORDER_INLINE __m512 lo64(__m512 a, __m512 b) {
    return _mm512_castpd_ps(_mm512_unpacklo_pd(_mm512_castps_pd(a), _mm512_castps_pd(b)));
}
ONE_ORDER_INLINE __m512 hi64(__m512 a, __m512 b) {
    return _mm512_castpd_ps(_mm512_unpackhi_pd(_mm512_castps_pd(a), _mm512_castps_pd(b)));
}
ONE_ORDER_INLINE __m512 even(__m512 a, __m512 b) { return _mm512_shuffle_f32x4(a, b, 0x88); }
ONE_ORDER_INLINE __m512 odd(__m512 a, __m512 b) { return _mm512_shuffle_f32x4(a, b, 0xdd); }

// The sums of the lanes of 16 vectors
ONE_ORDER_INLINE __m512 sum_lanes(const __m512 * a) {
    __m512 t[8], u[4], v[2];
    ONE_ORDER_UNROLL for (int i = 0; i < 8; i++) {
        t[i] = _mm512_add_ps(_mm512_unpacklo_ps(a[2 * i], a[2 * i + 1]), _mm512_unpackhi_ps(a[2 * i], a[2 * i + 1]));
    }
    ONE_ORDER_UNROLL for (int i = 0; i < 4; i++) {
        u[i] = _mm512_add_ps(lo64(t[2 * i], t[2 * i + 1]), hi64(t[2 * i], t[2 * i + 1]));
    }
    ONE_ORDER_UNROLL for (int i = 0; i < 2; i++) {
        v[i] = _mm512_add_ps(even(u[2 * i], u[2 * i + 1]), odd(u[2 * i], u[2 * i + 1]));
    }
    return _mm512_add_ps(even(v[0], v[1]), odd(v[0], v[1]));
}

// R queries (rows of q, `qs` floats apart) and 16 cells. blocks = head size / 16.
template <int R, bool HALF>
static void score_dot(int blocks, const float * q, int64_t qs, const char * const * keys, float * out, int64_t os) {
    constexpr int G = R == 1 ? 16 : R < 4 ? 8 : 4; // cells at once, so that all sums stay in registers
    __m512 sums[R][16];
    for (int g = 0; g < 16; g += G) {
        __m512 s[R][G];
        ONE_ORDER_UNROLL for (int i = 0; i < R * G; i++) { s[i / G][i % G] = _mm512_setzero_ps(); }
        for (int b = 0; b < blocks; b++) {
            __m512 x[R];
            ONE_ORDER_UNROLL for (int r = 0; r < R; r++) { x[r] = _mm512_loadu_ps(q + r * qs + 16 * b); }
            ONE_ORDER_UNROLL for (int c = 0; c < G; c++) {
                const __m512 k = load16<HALF>(keys[g + c], 16 * b);
                ONE_ORDER_UNROLL for (int r = 0; r < R; r++) { s[r][c] = _mm512_fmadd_ps(x[r], k, s[r][c]); }
            }
        }
        ONE_ORDER_UNROLL for (int i = 0; i < R * G; i++) { sums[i / G][g + i % G] = s[i / G][i % G]; }
    }
    ONE_ORDER_UNROLL for (int r = 0; r < R; r++) { _mm512_storeu_ps(out + r * os, sum_lanes(sums[r])); }
}

// ---------------------------------------------------------------- scores: the outer-product kernel

ONE_ORDER_INLINE void transpose16(__m512 * v) {
    __m512 t[16], u[16];
    ONE_ORDER_UNROLL for (int i = 0; i < 16; i += 2) {
        t[i]     = _mm512_unpacklo_ps(v[i], v[i + 1]);
        t[i + 1] = _mm512_unpackhi_ps(v[i], v[i + 1]);
    }
    ONE_ORDER_UNROLL for (int i = 0; i < 16; i += 4) {
        u[i]     = lo64(t[i], t[i + 2]);
        u[i + 1] = hi64(t[i], t[i + 2]);
        u[i + 2] = lo64(t[i + 1], t[i + 3]);
        u[i + 3] = hi64(t[i + 1], t[i + 3]);
    }
    ONE_ORDER_UNROLL for (int i = 0; i < 4; i++) {
        t[i]      = even(u[i], u[i + 4]);
        t[i + 4]  = odd(u[i], u[i + 4]);
        t[i + 8]  = even(u[i + 8], u[i + 12]);
        t[i + 12] = odd(u[i + 8], u[i + 12]);
    }
    ONE_ORDER_UNROLL for (int i = 0; i < 8; i++) {
        v[i]     = even(t[i], t[i + 8]);
        v[i + 8] = odd(t[i], t[i + 8]);
    }
}

// The keys of one tile by element: columns[d][cell]
template <bool HALF> static void pack_keys(int blocks, const char * const * keys, float * columns) {
    for (int g = 0; g < TILE; g += 16) {
        for (int b = 0; b < blocks; b++) {
            __m512 v[16];
            ONE_ORDER_UNROLL for (int i = 0; i < 16; i++) { v[i] = load16<HALF>(keys[g + i], 16 * b); }
            transpose16(v);
            ONE_ORDER_UNROLL for (int i = 0; i < 16; i++) { _mm512_store_ps(columns + (16 * b + i) * TILE + g, v[i]); }
        }
    }
}

// R queries and one tile. Two lanes at a time, in the order in which the lanes are summed.
template <int R>
static void score_outer(int blocks, const float * q, int64_t qs, const float * columns, float * out, int64_t os) {
    static const int lanes[8][2] = { { 0, 2 }, { 1, 3 }, { 4, 6 }, { 5, 7 }, { 8, 10 }, { 9, 11 }, { 12, 14 }, { 13, 15 } };
    constexpr int N = 4 * R; // vectors: R queries of 64 cells
    __m512 stored[3][N], x[N];
    for (int p = 0; p < 8; p++) {
        __m512 s[2][N];
        ONE_ORDER_UNROLL for (int i = 0; i < 2 * N; i++) { s[i / N][i % N] = _mm512_setzero_ps(); }
        for (int b = 0; b < blocks; b++) {
            ONE_ORDER_UNROLL for (int e = 0; e < 2; e++) {
                const int     d = 16 * b + lanes[p][e];
                const float * k = columns + d * TILE;
                const __m512  k0 = _mm512_load_ps(k), k1 = _mm512_load_ps(k + 16);
                const __m512  k2 = _mm512_load_ps(k + 32), k3 = _mm512_load_ps(k + 48);
                ONE_ORDER_UNROLL for (int r = 0; r < R; r++) {
                    const __m512 y = _mm512_set1_ps(q[r * qs + d]);
                    s[e][4 * r]     = _mm512_fmadd_ps(y, k0, s[e][4 * r]);
                    s[e][4 * r + 1] = _mm512_fmadd_ps(y, k1, s[e][4 * r + 1]);
                    s[e][4 * r + 2] = _mm512_fmadd_ps(y, k2, s[e][4 * r + 2]);
                    s[e][4 * r + 3] = _mm512_fmadd_ps(y, k3, s[e][4 * r + 3]);
                }
            }
        }
        ONE_ORDER_UNROLL for (int i = 0; i < N; i++) { x[i] = _mm512_add_ps(s[0][i], s[1][i]); }
        // A finished subtree is added to the stored one of the same height.
        int h = 0;
        for (int m = p; m & 1; m >>= 1, h++) {
            ONE_ORDER_UNROLL for (int i = 0; i < N; i++) { x[i] = _mm512_add_ps(stored[h][i], x[i]); }
        }
        if (p < 7) {
            ONE_ORDER_UNROLL for (int i = 0; i < N; i++) { stored[h][i] = x[i]; }
        }
    }
    ONE_ORDER_UNROLL for (int i = 0; i < N; i++) { _mm512_storeu_ps(out + i / 4 * os + 16 * (i % 4), x[i]); }
}

// ---------------------------------------------------------------- softmax

// exp(x) for x <= 0, with the words of ggml_v_expf from ggml (vec.h)
ONE_ORDER_INLINE __m512 exp16(__m512 x) {
    const __m512 shift = _mm512_set1_ps(0x1.8p23f);
    const __m512 z = _mm512_fmadd_ps(x, _mm512_set1_ps(0x1.715476p+0f), shift);
    const __m512 n = _mm512_sub_ps(z, shift);
    const __m512 b = _mm512_fnmadd_ps(n, _mm512_set1_ps(0x1.7f7d1cp-20f), _mm512_fnmadd_ps(n, _mm512_set1_ps(0x1.62e4p-1f), x));
    const __mmask16 tiny = _mm512_cmp_ps_mask(_mm512_abs_ps(n), _mm512_set1_ps(192), _CMP_GT_OQ);
    const __m512 u = _mm512_mul_ps(b, b);
    const __m512 high = _mm512_fmadd_ps(_mm512_set1_ps(0x1.0e4020p-7f), b, _mm512_set1_ps(0x1.573e2ep-5f));
    const __m512 mid = _mm512_fmadd_ps(_mm512_set1_ps(0x1.555e66p-3f), b, _mm512_set1_ps(0x1.fffdb6p-2f));
    const __m512 low = _mm512_fmadd_ps(_mm512_set1_ps(0x1.ffffecp-1f), b, _mm512_set1_ps(1.0f));
    return _mm512_maskz_scalef_ps(_knot_mask16(tiny), _mm512_fmadd_ps(_mm512_fmadd_ps(high, u, mid), u, low), n);
}

// Turns n scores (whole tiles) into weights. Returns 1 / total, or 0 if every cell is hidden.
static float softmax(int64_t n, float * s) {
    __m512 most = _mm512_set1_ps(-INFINITY);
    for (int64_t i = 0; i < n; i += 16) { most = _mm512_max_ps(most, _mm512_loadu_ps(s + i)); }
    const float top = _mm512_reduce_max_ps(most);
    if (top == -INFINITY) {
        memset(s, 0, n * sizeof(float));
        return 0.0f;
    }
    __m512i units = _mm512_setzero_si512();
    for (int64_t i = 0; i < n; i += 16) {
        const __m512 w = exp16(_mm512_sub_ps(_mm512_loadu_ps(s + i), _mm512_set1_ps(top)));
        const __m512 g = _mm512_mul_ps(w, _mm512_set1_ps(0x1p40f));
        _mm512_storeu_ps(s + i, w);
        units = _mm512_add_epi64(units, _mm512_cvtps_epi64(_mm512_castps512_ps256(g)));
        units = _mm512_add_epi64(units, _mm512_cvtps_epi64(_mm512_extractf32x8_ps(g, 1)));
    }
    return 1.0f / (float) ((double) _mm512_reduce_add_epi64(units) * 0x1p-40);
}

// ---------------------------------------------------------------- values

// sum[r][d0 .. d0 + 16 D) += the cells of one tile, for R rows of weights
template <int R, int D, bool HALF>
static void add_values(const float * w, int64_t ws, const char * const * values, int64_t d0, float * sum, int64_t ss) {
    __m512 s[R][D];
    ONE_ORDER_UNROLL for (int i = 0; i < R * D; i++) { s[i / D][i % D] = _mm512_loadu_ps(sum + i / D * ss + d0 + 16 * (i % D)); }
    for (int c = 0; c < TILE; c++) {
        __m512 x[R];
        ONE_ORDER_UNROLL for (int r = 0; r < R; r++) { x[r] = _mm512_set1_ps(w[r * ws + c]); }
        ONE_ORDER_UNROLL for (int d = 0; d < D; d++) {
            const __m512 v = load16<HALF>(values[c], d0 + 16 * d);
            ONE_ORDER_UNROLL for (int r = 0; r < R; r++) { s[r][d] = _mm512_fmadd_ps(x[r], v, s[r][d]); }
        }
    }
    ONE_ORDER_UNROLL for (int i = 0; i < R * D; i++) { _mm512_storeu_ps(sum + i / D * ss + d0 + 16 * (i % D), s[i / D][i % D]); }
}

template <int R, bool HALF>
static void add_blocks(const float * w, int64_t ws, const char * const * values, int64_t size, float * sum, int64_t ss) {
    int64_t d = 0;
    if (R <= 3) {
        for (; d + 128 <= size; d += 128) { add_values<R, 8, HALF>(w, ws, values, d, sum, ss); }
    }
    for (; d + 64 <= size; d += 64) { add_values<R, 4, HALF>(w, ws, values, d, sum, ss); }
    for (; d < size; d += 16) { add_values<R, 1, HALF>(w, ws, values, d, sum, ss); }
}

template <bool HALF>
static void add_rows(int n, const float * w, int64_t ws, const char * const * values, int64_t size, float * sum, int64_t ss) {
    while (n > 0) {
        const int r = n >= 6 ? 6 : n == 5 ? 3 : n;
        switch (r) {
            case 6: add_blocks<6, HALF>(w, ws, values, size, sum, ss); break;
            case 4: add_blocks<4, HALF>(w, ws, values, size, sum, ss); break;
            case 3: add_blocks<3, HALF>(w, ws, values, size, sum, ss); break;
            case 2: add_blocks<2, HALF>(w, ws, values, size, sum, ss); break;
            default: add_blocks<1, HALF>(w, ws, values, size, sum, ss); break;
        }
        n -= r;
        w += r * ws;
        sum += r * ss;
    }
}

// ---------------------------------------------------------------- the operator

// How the work is split. This may depend on the threads. The words do not.
//
//   few rows   Threads share the tiles to compute all scores, then the rows for softmax and values.
//              For very few rows the values are also split over the elements.
//   many rows  A unit is some heads of one key head with up to 64 queries, from start to end.
struct attention_plan {
    bool    supported, few;
    int64_t dk, dv, queries, heads, key_heads, streams, cells, tiles;
    int64_t group;                    // query heads per key head
    int64_t rows;                     // streams * heads * queries
    int64_t unit_heads, unit_queries; // many rows: size of a unit
    size_t  shared, per_thread;       // bytes of the work buffer
};

static attention_plan plan_attention(const ggml_tensor * dst, int threads) {
    const ggml_tensor * q = dst->src[0], * k = dst->src[1], * v = dst->src[2], * mask = dst->src[3], * list = dst->src[5];
    attention_plan p = {};
    float bias, clamp;
    memcpy(&bias, (const float *) dst->op_params + 1, sizeof(float));
    memcpy(&clamp, (const float *) dst->op_params + 2, sizeof(float));
    const auto real = [](const ggml_tensor * t) { return t->type == GGML_TYPE_F16 || t->type == GGML_TYPE_F32; };

    p.dk = k->ne[0], p.dv = v->ne[0], p.queries = q->ne[1], p.heads = q->ne[2], p.key_heads = k->ne[2], p.streams = q->ne[3];
    p.supported = q->type == GGML_TYPE_F32 && real(k) && real(v) && p.dk % 16 == 0 && p.dv % 16 == 0
        && !dst->src[4] && !dst->src[6] && !dst->src[7] && bias == 0 && clamp == 0
        && (!mask || (mask->type == GGML_TYPE_F16 && mask->ne[2] == 1))
        && v->ne[2] == p.key_heads && p.heads % p.key_heads == 0
        && p.streams % k->ne[3] == 0 && p.streams % v->ne[3] == 0 // slices of a unified cache share its keys and values
        && (!list || list->ne[1] == p.streams);
    if (!p.supported) {
        return p;
    }
    p.cells = list ? list->ne[0] : k->ne[1];
    p.tiles = (p.cells + TILE - 1) / TILE;
    p.group = p.heads / p.key_heads;
    p.rows  = p.streams * p.heads * p.queries;

    const int64_t row = p.tiles * TILE; // scores per row
    const int64_t unit = MAX((int64_t) 6, MIN(p.group * 64, ((int64_t) 1 << 20) / row)); // up to 4 MiB of scores
    p.unit_heads   = MAX((int64_t) 1, MIN(p.group, unit / 64));
    p.unit_queries = MIN((int64_t) 64, unit / p.unit_heads);
    const int64_t most = p.unit_heads * p.unit_queries; // more threads only make a unit smaller
    const auto scarce = [&] { // fewer than four units per thread
        return threads > 1 && 4 * threads > p.streams * p.key_heads * ((p.group + p.unit_heads - 1) / p.unit_heads)
                                                * ((p.queries + p.unit_queries - 1) / p.unit_queries);
    };
    while (scarce() && p.unit_heads > 1) { p.unit_heads = (p.unit_heads + 1) / 2; }
    const bool fits = p.rows * row <= (int64_t) 8 << 20; // 32 MiB of scores
    p.few = fits && (p.queries < 64 || scarce());
    while (scarce() && p.unit_queries > 24) { p.unit_queries = (p.unit_queries + 1) / 2; }

    // The buffer holds both ways for any number of threads up to the planned one.
    p.shared = 512 + (fits ? GGML_PAD(p.streams * p.tiles, 64) + p.rows * (row * sizeof(float) + p.dv * sizeof(float) + sizeof(float)) : 0);
    p.shared = GGML_PAD(p.shared, 64);
    p.per_thread = GGML_PAD((TILE * (p.dk + p.dv) + most * (row + p.dv + 1)) * sizeof(float) + p.tiles * sizeof(int), 64);
    return p;
}

class attention {
  public:
    attention(const attention_plan & p, const ggml_compute_params * params, ggml_tensor * dst) :
        p(p), params(params), dst(dst), q(dst->src[0]), k(dst->src[1]), v(dst->src[2]), mask(dst->src[3]), list(dst->src[5]),
        half_keys(k->type == GGML_TYPE_F16), half_values(v->type == GGML_TYPE_F16), row(p.tiles * TILE) {
        memcpy(&scale, dst->op_params, sizeof(float));
        work    = (char *) GGML_PAD((uintptr_t) params->wdata, 64);
        columns = (float *) (work + p.shared + params->ith * p.per_thread);
        wide    = columns + TILE * p.dk;
        own     = wide + TILE * p.dv;
    }

    void compute() {
        if (params->ith == 0) {
            for (int i = 0; i < 3; i++) { counter(i).store(0, std::memory_order_relaxed); }
        }
        ggml_barrier(params->threadpool);
        if (p.few) { few_rows(); } else { many_rows(); }
    }

  private:
    const attention_plan & p;
    const ggml_compute_params * params;
    ggml_tensor * dst;
    const ggml_tensor * q, * k, * v, * mask, * list;
    const bool half_keys, half_values;
    const int64_t row;                // scores per row
    float   scale;
    char  * work;                     // shared: three counters, then what few_rows needs
    float * columns, * wide, * own;   // of this thread: keys by element, values as F32, the rest

    std::atomic<int64_t> & counter(int i) const { return *(std::atomic<int64_t> *) (work + 64 * i); }
    int64_t next(int i) const { return counter(i).fetch_add(1, std::memory_order_relaxed); }

    // Cell number c of the list of stream s, or -1 for a hole
    int64_t cell(int64_t s, int64_t c) const {
        return c >= p.cells ? -1 : list ? ((const int32_t *) ((const char *) list->data + s * list->nb[1]))[c] : c;
    }
    const uint16_t * mask_row(int64_t s, int64_t i) const {
        return (const uint16_t *) ((const char *) mask->data + i * mask->nb[1] + s % mask->ne[3] * mask->nb[3]);
    }

    // Can any of the queries [q0, q1) see a cell of tile t?
    bool visible(int64_t s, int64_t t, int64_t q0, int64_t q1) const {
        const int64_t c = t * TILE, n = MIN((int64_t) TILE, p.cells - c);
        bool any = !list;
        for (int64_t i = 0; i < n && !any; i++) { any = cell(s, c + i) >= 0; }
        if (!any || !mask) {
            return any;
        }
        const __mmask64 used = n == TILE ? ~0ull : (1ull << n) - 1;
        const __m512i   hidden = _mm512_set1_epi16((short) 0xfc00);
        for (int64_t i = q0; i < q1; i++) {
            const uint16_t * m = mask_row(s, i) + c;
            const __mmask32 a = (__mmask32) used, b = (__mmask32) (used >> 32);
            if (_mm512_mask_cmpneq_epi16_mask(a, _mm512_maskz_loadu_epi16(a, m), hidden)
                | _mm512_mask_cmpneq_epi16_mask(b, _mm512_maskz_loadu_epi16(b, m + 32), hidden)) {
                return true;
            }
        }
        return false;
    }

    // Rows of keys or values of tile t. A hole points to cell 0 and is hidden later.
    void pointers(const ggml_tensor * x, int64_t s, int64_t head, int64_t t, const char ** out) const {
        const char * base = (const char *) x->data + head * x->nb[2] + s / (p.streams / x->ne[3]) * x->nb[3];
        for (int64_t i = 0; i < TILE; i++) { out[i] = base + MAX((int64_t) 0, cell(s, t * TILE + i)) * x->nb[1]; }
    }

    void pack(const char * const * keys) const {
        if (half_keys) { pack_keys<true>(p.dk / 16, keys, columns); } else { pack_keys<false>(p.dk / 16, keys, columns); }
    }

    // Scores of n queries of one head for one tile, scaled and masked
    void score(int64_t s, int64_t head, int64_t i0, int n, int64_t t, const char * const * keys, bool packed, float * out, int64_t os) const {
        const int     blocks = p.dk / 16;
        const int64_t qs = q->nb[1] / sizeof(float);
        const float * x = (const float *) ((const char *) q->data + i0 * q->nb[1] + head * q->nb[2] + s * q->nb[3]);
        for (int r = 0, step; r < n; r += step) {
            const float * y = x + r * qs;
            float * o = out + r * os;
            step = MIN(n - r, packed ? 3 : 4);
            if (packed) {
                switch (step) {
                    case 3: score_outer<3>(blocks, y, qs, columns, o, os); break;
                    case 2: score_outer<2>(blocks, y, qs, columns, o, os); break;
                    default: score_outer<1>(blocks, y, qs, columns, o, os); break;
                }
                continue;
            }
            for (int g = 0; g < TILE; g += 16) {
                if (half_keys) { score_cells<true>(step, blocks, y, qs, keys + g, o + g, os); }
                else { score_cells<false>(step, blocks, y, qs, keys + g, o + g, os); }
            }
        }
        scale_and_mask(s, i0, n, t, out, os);
    }

    template <bool HALF>
    static void score_cells(int n, int blocks, const float * x, int64_t qs, const char * const * keys, float * out, int64_t os) {
        switch (n) {
            case 4: score_dot<4, HALF>(blocks, x, qs, keys, out, os); break;
            case 3: score_dot<3, HALF>(blocks, x, qs, keys, out, os); break;
            case 2: score_dot<2, HALF>(blocks, x, qs, keys, out, os); break;
            default: score_dot<1, HALF>(blocks, x, qs, keys, out, os); break;
        }
    }

    void scale_and_mask(int64_t s, int64_t i0, int n, int64_t t, float * out, int64_t os) const {
        const __m512 factor = _mm512_set1_ps(scale), hidden = _mm512_set1_ps(-INFINITY);
        const bool holes = list || (t + 1) * TILE > p.cells;
        __mmask64 hole = 0;
        if (holes) {
            for (int i = 0; i < TILE; i++) { hole |= (__mmask64) (cell(s, t * TILE + i) < 0) << i; }
        }
        for (int r = 0; r < n; r++) {
            const uint16_t * m = mask ? mask_row(s, i0 + r) + t * TILE : nullptr;
            for (int g = 0; g < TILE; g += 16) {
                const __mmask16 h = (__mmask16) (hole >> g);
                const __m256i   bits = m ? _mm256_maskz_loadu_epi16((__mmask16) ~h, m + g) : _mm256_setzero_si256();
                const __mmask16 off = h | _mm256_cmpeq_epi16_mask(bits, _mm256_set1_epi16((short) 0xfc00));
                const __m512    x = _mm512_fmadd_ps(_mm512_loadu_ps(out + r * os + g), factor, _mm512_cvtph_ps(bits));
                _mm512_storeu_ps(out + r * os + g, _mm512_mask_blend_ps(off, x, hidden));
            }
        }
    }

    // sum += the values of one tile, for n rows of weights. For six rows or more, F16 is converted once.
    void add(int n, const float * w, int64_t ws, const char ** values, int64_t size, float * sum, int64_t ss) const {
        if (half_values && n < 6) {
            add_rows<true>(n, w, ws, values, size, sum, ss);
            return;
        }
        const char * wide_rows[TILE];
        if (half_values) {
            for (int c = 0; c < TILE; c++) {
                float * x = wide + c * size;
                for (int64_t d = 0; d < size; d += 16) { _mm512_storeu_ps(x + d, load16<true>(values[c], d)); }
                wide_rows[c] = (const char *) x;
            }
        }
        add_rows<false>(n, w, ws, half_values ? wide_rows : values, size, sum, ss);
    }

    void store(int64_t s, int64_t head, int64_t i, const float * sum, float inverse) const {
        float * out = (float *) ((char *) dst->data + (s * dst->ne[2] * dst->ne[1] + head + i * dst->ne[1]) * dst->nb[1]);
        for (int64_t d = 0; d < p.dv; d += 16) {
            const __m512 x = _mm512_add_ps(_mm512_loadu_ps(sum + d), _mm512_setzero_ps());
            _mm512_storeu_ps(out + d, _mm512_mul_ps(x, _mm512_set1_ps(inverse)));
        }
    }

    // A row is (stream, head, query), in this order.
    void few_rows() const {
        uint8_t * shown = (uint8_t *) work + 512; // per stream and tile
        float * scores = (float *) (shown + GGML_PAD(p.streams * p.tiles, 64)), * sums = scores + p.rows * row, * inverse = sums + p.rows * p.dv;
        const int     threads = params->nth;
        const int64_t per_key = p.group * p.queries; // rows that share their keys and values
        const char  * cells[TILE];

        // 1. All scores, by tile
        const bool packed = per_key >= 6;
        for (int64_t u; (u = next(0)) < p.streams * p.key_heads * p.tiles;) {
            const int64_t t = u % p.tiles, key = u / p.tiles % p.key_heads, s = u / p.tiles / p.key_heads;
            const bool any = visible(s, t, 0, p.queries);
            if (key == 0) { shown[s * p.tiles + t] = any; }
            if (!any) { continue; }
            pointers(k, s, key, t, cells);
            if (packed) { pack(cells); }
            for (int64_t head = key * p.group; head < (key + 1) * p.group; head++) {
                score(s, head, 0, p.queries, t, cells, packed, scores + (s * p.heads + head) * p.queries * row + t * TILE, row);
            }
        }
        ggml_barrier(params->threadpool);

        // 2. Softmax over the shown tiles, moved together
        int * tiles = (int *) own;
        const auto find = [&](int64_t s) {
            int n = 0;
            for (int64_t t = 0; t < p.tiles; t++) { if (shown[s * p.tiles + t]) { tiles[n++] = t; } }
            return n;
        };
        const auto weigh = [&](int64_t r, int n) {
            float * x = scores + r * row;
            for (int j = 0; j < n; j++) { if (tiles[j] != j) { memcpy(x + j * TILE, x + tiles[j] * TILE, TILE * sizeof(float)); } }
            inverse[r] = softmax((int64_t) n * TILE, x);
            memset(sums + r * p.dv, 0, p.dv * sizeof(float));
        };
        const auto finish = [&](int64_t r) {
            store(r / (p.heads * p.queries), r / p.queries % p.heads, r % p.queries, sums + r * p.dv, inverse[r]);
        };

        // 3. Values, by rows
        if (p.rows >= 2 * threads) {
            const int64_t step = MAX((int64_t) 1, MIN((int64_t) 12, p.rows / (4 * threads)));
            for (int64_t u; (u = next(1)) * step < p.rows;) {
                const int64_t end = MIN(p.rows, (u + 1) * step);
                for (int64_t r = u * step, stop; r < end; r = stop) {
                    const int64_t key = r / per_key % p.key_heads, s = r / per_key / p.key_heads;
                    const int     n = find(s);
                    stop = MIN(end, (r / per_key + 1) * per_key);
                    for (int64_t i = r; i < stop; i++) { weigh(i, n); }
                    for (int j = 0; j < n; j++) {
                        pointers(v, s, key, tiles[j], cells);
                        add(stop - r, scores + r * row + j * TILE, row, cells, p.dv, sums + r * p.dv, p.dv);
                    }
                    for (int64_t i = r; i < stop; i++) { finish(i); }
                }
            }
            return;
        }

        // 3. Values, by two rows and 64 elements
        for (int64_t r; (r = next(1)) < p.rows;) { weigh(r, find(r / (p.heads * p.queries))); }
        ggml_barrier(params->threadpool);
        const int64_t twos = (per_key + 1) / 2, parts = (p.dv + 63) / 64;
        for (int64_t u; (u = next(2)) < p.streams * p.key_heads * twos * parts;) {
            const int64_t d = u % parts * 64, first = u / parts % twos * 2, g = u / parts / twos, r = g * per_key + first;
            const int     n = find(g / p.key_heads);
            for (int j = 0; j < n; j++) {
                pointers(v, g / p.key_heads, g % p.key_heads, tiles[j], cells);
                for (auto & c : cells) { c += d * (half_values ? sizeof(ggml_fp16_t) : sizeof(float)); }
                add(MIN((int64_t) 2, per_key - first), scores + r * row + j * TILE, row, cells, MIN((int64_t) 64, p.dv - d), sums + r * p.dv + d, p.dv);
            }
        }
        ggml_barrier(params->threadpool);
        for (int64_t r = params->ith; r < p.rows; r += threads) { finish(r); }
    }

    void many_rows() const {
        const int64_t most = p.unit_heads * p.unit_queries;
        float * scores = own, * sums = scores + most * row, * inverse = sums + most * p.dv;
        int   * tiles = (int *) (inverse + most);
        const int64_t parts = (p.queries + p.unit_queries - 1) / p.unit_queries, splits = (p.group + p.unit_heads - 1) / p.unit_heads;
        const int64_t across = p.streams * p.key_heads * splits;
        const char  * cells[TILE];
        for (int64_t u; (u = next(0)) < across * parts;) {
            const int64_t x = u % across, key = x / splits % p.key_heads, s = x / splits / p.key_heads;
            const int64_t h0 = x % splits * p.unit_heads, h1 = MIN(p.group, h0 + p.unit_heads);
            const int64_t i0 = (parts - 1 - u / across) * p.unit_queries; // the last queries see most cells, so they go first
            const int     n = MIN(p.queries - i0, p.unit_queries), rows = (h1 - h0) * n;
            int shown = 0;
            for (int64_t t = 0; t < p.tiles; t++) {
                if (!visible(s, t, i0, i0 + n)) { continue; }
                pointers(k, s, key, t, cells);
                pack(cells);
                for (int64_t h = h0; h < h1; h++) {
                    score(s, key * p.group + h, i0, n, t, cells, true, scores + (h - h0) * n * row + shown * TILE, row);
                }
                tiles[shown++] = t;
            }
            for (int r = 0; r < rows; r++) { inverse[r] = softmax((int64_t) shown * TILE, scores + r * row); }
            memset(sums, 0, rows * p.dv * sizeof(float));
            for (int j = 0; j < shown; j++) {
                pointers(v, s, key, tiles[j], cells);
                add(rows, scores + j * TILE, row, cells, p.dv, sums, p.dv);
            }
            for (int r = 0; r < rows; r++) { store(s, key * p.group + h0 + r / n, i0 + r % n, sums + r * p.dv, inverse[r]); }
        }
    }
};

// Returns false if ggml's one-query path has to do it.
static bool forward_attention(const ggml_compute_params * params, ggml_tensor * dst) {
    const attention_plan p = plan_attention(dst, params->nth);
    if (p.supported) {
        attention(p, params, dst).compute();
    }
    return p.supported;
}

} // namespace one_order
