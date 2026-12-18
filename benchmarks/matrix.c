/* Single-worker experiment. No changes to the pinned shared libraries.
 * Two independent switches: BF16 matrix order and attention order. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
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

void matrix_report(const char *phase) {
    fprintf(stderr, "mode=%d %s dot=%" PRIu64 " elements=%" PRIu64
            " attention=%d q>=64:%d\n", mode, phase, dots, elements, fa, long_queries);
    uint64_t expected = 0;
    if (!used || !fa) abort();
    for (unsigned i = 0; i < used; ++i) {
        struct shape p = shapes[i];
        fprintf(stderr, "  m=%" PRId64 " n=%" PRId64 " k=%" PRId64
                " strides=%" PRId64 ",%" PRId64 ",%" PRId64 " dispatch=%d calls=%" PRIu64 "\n",
                p.m, p.n, p.k, p.lda, p.ldb, p.ldc, p.how, p.calls);
        if (!p.how) expected += p.m*p.n*p.calls;
    }
    if (expected != dots) abort();
    if (mode >= 4) {
        uint64_t replaced = 0;
        for (unsigned i = 0; i < used; ++i) {
            struct shape p = shapes[i];
            if (p.n >= (mode >= 8 ? 4 : 2)) {
                if (p.how != mode) abort();
                replaced += p.m*p.n*p.calls;
            }
        }
        if (replaced != verified) abort();
        fprintf(stderr, "  verified matrix outputs=%" PRIu64 "\n", verified);
    }
    verified = 0;
    used = 0;
    dots = elements = 0;
    fa = long_queries = 0;
}
#endif

void ggml_compute_forward_flash_attn_ext(const struct ggml_compute_params *p,
                                         struct ggml_tensor *dst) {
    if (p->ith || p->nth != 1) abort();
#ifdef MATRIX_TRACE
    ++fa;
    long_queries += dst->src[0]->ne[1] >= 64;
#endif
    struct ggml_compute_params local = *p;
    if (mode == 2 || mode == 3 || (mode >= 5 && mode <= 7)) local.use_ref = true;
    original_attention(&local, dst);
}

void matrix_init(void) {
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
    mode = c - '0';
    if (mode < 0 || mode > 9) abort();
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
    if (mode >= 8) {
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
    if (params->nth != 1 || params->ith || params->use_ref) abort();
    static const enum product products[] = {
        [4] = PACKED_ROWS, [5] = PACKED_ROWS, [6] = PLAIN_ROWS, [7] = GGML_ROWS,
        [8] = PACKED_BATCH, [9] = PLAIN_BATCH,
    };
    int how = 0;
    if (mode >= 4 && matrix_product(products[mode], original_row, m, n, k, a, lda, b, ldb, c, ldc) == READY) {
        how = mode;
#ifdef MATRIX_TRACE
        compare(params, m, n, k, a, b, c);
#endif
    } else if (mode == 0 || mode == 3 || mode >= 8) {
        how = sgemm(params, m, n, k, a, lda, b, ldb, c, ldc, ta, tb, tc);
    }
#ifdef MATRIX_TRACE
    count(m, n, k, lda, ldb, ldc, how);
#endif
    return how != 0;
}
