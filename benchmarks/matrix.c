/* Single-worker experiment. No changes to the pinned shared libraries.
 * Two independent switches: BF16 matrix order and attention order. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "matrix.h"
#include "../experiments/matrix/product.h"
#include "ggml-cpu.h"
#include "ggml-cpu-impl.h"
#include "llamafile/sgemm.h"

typedef void dot(int, float *, size_t, ggml_bf16_t *, size_t, ggml_bf16_t *, size_t, int);
typedef void attention(const struct ggml_compute_params *, struct ggml_tensor *);
static attention *original_attention;
static __typeof__(llamafile_sgemm) *sgemm;
static dot *row;
static int mode;
static struct matrix_stats stats;
/* Only the thread that initialized the driver may execute these calls.
 * Its own schedstat is sampled around each monitored command. */
static _Thread_local bool owner;

/* 0..3 isolate the two order switches. Later commands attempt a product
 * and inherit the indicated reference on DECLINE or REDO. The last
 * two fields independently predict dispatch on this model's shapes.
 * Zero in wide_min disables the multi-column path. S is reserved for
 * running the unmodified model one token at a time. */
#define LETTER(c) [10+(c)-'A']
static const struct policy {
    bool rows, vector;
    enum product product;
    unsigned wide_min;
    bool one;
} policies[] = {
    [0] = {false, false, 0, 0, false}, [1] = {true, false, 0, 0, false},
    [2] = {true, true, 0, 0, false},   [3] = {false, true, 0, 0, false},
    [4] = {true, false, PACKED_ROWS, 2, false},
    [5] = {true, true, PACKED_ROWS, 2, false},
    [6] = {true, true, PLAIN_ROWS, 2, false},
    [7] = {true, true, GGML_ROWS, 2, false},
    [8] = {false, false, PACKED_BATCH, 4, false},
    [9] = {false, false, PLAIN_BATCH, 4, false},
    LETTER('A') = {true, true, NARROW_ROWS, 2, false},
    LETTER('B') = {true, true, TILE_4x2, 2, false},
    LETTER('C') = {true, true, TILE_4x3, 3, false},
    LETTER('D') = {true, true, TILE_6x2, 2, false},
    LETTER('E') = {true, true, TILE_8x1, 0, true},
    LETTER('F') = {true, true, TILE_12x1, 0, true},
    LETTER('G') = {true, true, TREE_4x2, 2, false},
    LETTER('H') = {true, true, TREE_4x3, 3, false},
    LETTER('I') = {true, true, TREE_6x2, 2, false},
    LETTER('J') = {true, true, TREE_8x1, 0, true},
    LETTER('K') = {true, true, TREE_12x1, 0, true},
    LETTER('L') = {true, true, PANEL_ONE, 3, false},
    LETTER('M') = {true, true, PANEL_ALL, 3, false},
    LETTER('N') = {true, true, HYBRID_12, 2, true},
    LETTER('O') = {true, true, GGML_ONE, 0, true},
    LETTER('P') = {false, false, PACKED_4x6, 6, false},
    LETTER('Q') = {false, false, PACKED_6x4, 4, false},
    LETTER('R') = {false, false, PLAIN_4x6, 6, false},
    LETTER('T') = {false, false, PLAIN_6x4, 4, false},
    LETTER('U') = {true, true, HYBRID_8, 2, true},
    LETTER('V') = {true, true, HYBRID_TREE, 2, true},
};
#undef LETTER

struct matrix_stats matrix_counts(void) { return stats; }

/* Frozen shape counts in SmolLM2-135M. The last four calls have only
 * one column when requesting just the final logit vector. */
static int expected_dispatch(unsigned n) {
    const struct policy p = policies[mode];
    if ((p.one && n == 1) || (p.wide_min && n >= p.wide_min)) return mode;
    return !p.rows && n > 1;
}

void matrix_verify(int prompt, int steps, int all_logits, int sequential) {
    uint64_t passes = (sequential ? prompt : 1) + steps;
    uint64_t wide = sequential || prompt == 1 ? 0 : all_logits ? 211 : 207;
    int how = expected_dispatch(prompt);
    uint64_t ready = how >= 4 ? wide : 0;
    uint64_t batch = how == 1 ? wide : 0;
    uint64_t words = ready ? (all_logits ? 204672 : 151872) * (uint64_t)prompt : 0;
    if (expected_dispatch(1) >= 4) {
        ready += 211*passes - wide;
        words += 204672*(passes - !!wide) + (wide && !all_logits ? 52800 : 0);
    }
    if (stats.rows != 211*passes - batch - ready || stats.batch != batch ||
        stats.ready != ready || stats.words != words || stats.redo ||
        stats.attention != 30*passes || stats.vector != (policies[mode].vector ? 30*passes : 0) ||
        stats.large != (uint64_t)(!sequential && prompt >= 64 ? 30 : 0)) {
        fprintf(stderr, "mode %d: row=%" PRIu64 " batch=%" PRIu64 " ready=%" PRIu64
                " redo=%" PRIu64 " words=%" PRIu64 " attention=%" PRIu64
                " vector=%" PRIu64 " large=%" PRIu64 "\n",
                mode, stats.rows, stats.batch, stats.ready, stats.redo, stats.words,
                stats.attention, stats.vector, stats.large);
        abort();
    }
}

static void original_row(int k, float *c, const void *a, const void *b) {
    row(k, c, 0, (ggml_bf16_t *)a, 0, (ggml_bf16_t *)b, 0, 1);
}

#ifdef MATRIX_TRACE
enum { limit = 64 };
struct shape {
    int64_t m, n, k, lda, ldb, ldc;
    int how;
    uint64_t calls;
};
static struct shape shapes[limit];
static unsigned used;
static uint64_t dots, elements;
static int fa, long_queries;
static uint64_t verified;

static void count(int64_t m, int64_t n, int64_t k, int64_t lda,
                  int64_t ldb, int64_t ldc, int how) {
    for (unsigned i = 0; i < used; ++i) {
        struct shape *p = &shapes[i];
        if (p->m == m && p->n == n && p->k == k && p->lda == lda &&
            p->ldb == ldb && p->ldc == ldc && p->how == how) {
            ++p->calls;
            return;
        }
    }
    if (used == limit) abort();
    shapes[used++] = (struct shape){m, n, k, lda, ldb, ldc, how, 1};
}

void ggml_vec_dot_bf16(int n, float *s, size_t bs, ggml_bf16_t *x, size_t bx,
                       ggml_bf16_t *y, size_t by, int nrc) {
    if (nrc != 1 || n < 0) abort();
    ++dots;
    elements += (uint64_t)n;
    row(n, s, bs, x, bx, y, by, nrc);
}

static uint64_t frequency(struct shape p, int q, int repeats, int all_logits) {
    static const struct { int m, k, total, final; } layers[] = {
        {576,576,60,0}, {192,576,60,0}, {1536,576,60,2}, {576,1536,30,1}, {49152,576,1,1}
    };
    for (size_t i = 0; i < sizeof layers/sizeof *layers; ++i) {
        if (layers[i].m != p.m || layers[i].k != p.k) continue;
        int last = all_logits ? 0 : layers[i].final;
        return repeats * ((p.n == q ? layers[i].total - last : 0) + (p.n == 1 ? last : 0));
    }
    return 0;
}

void matrix_report(const char *phase, int queries, int repeats, int all_logits) {
    fprintf(stderr, "mode=%d %s dot=%" PRIu64 " elements=%" PRIu64
            " attention=%d q>=64:%d\n", mode, phase, dots, elements, fa, long_queries);
    uint64_t expected = 0, pairs = 0, calls = 0, replaced = 0;
    if (!used || fa != 30*repeats || long_queries != (queries >= 64 ? fa : 0)) abort();
    for (unsigned i = 0; i < used; ++i) {
        struct shape p = shapes[i];
        fprintf(stderr, "  m=%" PRId64 " n=%" PRId64 " k=%" PRId64
                " strides=%" PRId64 ",%" PRId64 ",%" PRId64 " dispatch=%d calls=%" PRIu64 "\n",
                p.m, p.n, p.k, p.lda, p.ldb, p.ldc, p.how, p.calls);
        if (p.lda != p.k || p.ldb != p.k || p.ldc != p.m ||
            p.how != expected_dispatch((int)p.n) ||
            p.calls != frequency(p, queries, repeats, all_logits)) abort();
        calls += p.calls;
        if (!p.how) {
            expected += p.m*p.n*p.calls;
            pairs += p.m*p.n*p.calls*p.k;
        }
        if (p.how >= 4) replaced += p.m*p.n*p.calls;
    }
    if (calls != 211u*repeats || expected != dots || pairs != elements || replaced != verified)
        abort();
    if (mode >= 4) fprintf(stderr, "  verified matrix outputs=%" PRIu64 "\n", verified);
    verified = 0;
    used = 0;
    dots = elements = 0;
    fa = long_queries = 0;
}
#endif

void ggml_compute_forward_flash_attn_ext(const struct ggml_compute_params *p,
                                         struct ggml_tensor *dst) {
    if (!owner || p->ith || p->nth != 1 || p->use_ref) abort();
#ifdef MATRIX_TRACE
    ++fa;
    long_queries += dst->src[0]->ne[1] >= 64;
#endif
    struct ggml_compute_params local = *p;
    if (policies[mode].vector) local.use_ref = true;
    ++stats.attention;
    stats.vector += local.use_ref;
    stats.large += dst->src[0]->ne[1] >= 64;
    original_attention(&local, dst);
}

void matrix_init(void) {
    owner = true;
    original_attention = dlsym(RTLD_NEXT, "ggml_compute_forward_flash_attn_ext");
    if (!original_attention || original_attention == ggml_compute_forward_flash_attn_ext) abort();
    sgemm = dlsym(RTLD_NEXT, "llamafile_sgemm");
    if (!sgemm || sgemm == llamafile_sgemm) abort();
    row = dlsym(RTLD_NEXT, "ggml_vec_dot_bf16");
    if (!row) abort();
#ifdef MATRIX_TRACE
    if (row == ggml_vec_dot_bf16 ||
        ggml_get_type_traits_cpu(GGML_TYPE_BF16)->vec_dot != (ggml_vec_dot_t)ggml_vec_dot_bf16)
        abort();
#else
    if (ggml_get_type_traits_cpu(GGML_TYPE_BF16)->vec_dot != (ggml_vec_dot_t)row) abort();
#endif
}

void matrix_select(int c) {
    if (!owner) abort();
    if (c >= '0' && c <= '9') mode = c - '0';
    else if (c >= 'A' && c <= 'Z' && c != 'S') mode = 10 + c - 'A';
    else abort();
    if ((unsigned)mode >= sizeof policies/sizeof *policies) abort();
    stats = (struct matrix_stats){0};
}

#ifdef MATRIX_TRACE
/* Audit the intermediate matrix before any consuming operator. Both
 * references go straight to the linked runtime, bypassing the counters. */
static void compare(const struct ggml_compute_params *params, int64_t m, int64_t n, int64_t k,
                    const ggml_bf16_t *a, const ggml_bf16_t *b, const float *c) {
    size_t bytes = (size_t)m*n*sizeof(float);
    float *want = malloc(bytes);
    if (!want) abort();
    memset(want, 0x55, bytes);
    if (!policies[mode].rows) {
        if (!sgemm(params, m, n, k, a, k, b, k, want, m,
                   GGML_TYPE_BF16, GGML_TYPE_BF16, GGML_TYPE_F32)) abort();
    } else {
        for (int64_t j = 0; j < n; ++j)
            for (int64_t i = 0; i < m; ++i)
                original_row((int)k, want + j*m + i, a + i*k, b + j*k);
    }
    if (memcmp(c, want, bytes)) {
        size_t i = 0;
        while (!memcmp(c+i, want+i, sizeof(float))) ++i;
        fprintf(stderr, "mode %d matrix %" PRId64 "x%" PRId64 "x%" PRId64
                " at %zu: %a expected %a\n", mode, m, n, k, i, c[i], want[i]);
        abort();
    }
    verified += m*n;
    free(want);
}
#endif

bool llamafile_sgemm(const struct ggml_compute_params *params, int64_t m, int64_t n, int64_t k,
                     const void *a, int64_t lda, const void *b, int64_t ldb,
                     void *c, int64_t ldc, int ta, int tb, int tc) {
    if (ta != GGML_TYPE_BF16 || tb != GGML_TYPE_BF16 || tc != GGML_TYPE_F32)
        return sgemm(params, m, n, k, a, lda, b, ldb, c, ldc, ta, tb, tc);
    if (!owner || params->nth != 1 || params->ith || params->use_ref) abort();
    enum matrix_status status = mode < 4 ? DECLINE :
        matrix_product(policies[mode].product, original_row, m, n, k, a, lda, b, ldb, c, ldc);
    int how = 0;
    if (status == READY) {
        how = mode;
        ++stats.ready;
        stats.words += (uint64_t)m*n;
#ifdef MATRIX_TRACE
        compare(params, m, n, k, a, b, c);
#endif
    } else {
        if (status == REDO) {
            ++stats.redo;
#ifdef MATRIX_GUARDS
            /* A signaling NaN cannot be a result of either reference.
             * Expose a partial rewrite even when all old answers were right. */
            uint32_t poison = 0x7f800001;
            for (int64_t i = 0; i < m*n; ++i) memcpy((float *)c+i, &poison, 4);
#endif
        }
        if (!policies[mode].rows)
            how = sgemm(params, m, n, k, a, lda, b, ldb, c, ldc, ta, tb, tc);
        if (how) ++stats.batch;
        else ++stats.rows;
    }
#ifdef MATRIX_TRACE
    count(m, n, k, lda, ldb, ldc, how);
#endif
    return how != 0;
}
