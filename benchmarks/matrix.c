/* Single-worker experiment. No changes to the pinned shared libraries.
 * Two independent switches: BF16 matrix order and attention order. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <inttypes.h>
#include <stdio.h>
#include "ggml-cpu.h"
#include "ggml-cpu-impl.h"
#include "llamafile/sgemm.h"

typedef void dot(int, float *, size_t, ggml_bf16_t *, size_t, ggml_bf16_t *, size_t, int);
typedef void attention(const struct ggml_compute_params *, struct ggml_tensor *);
static attention *original_attention;
static __typeof__(llamafile_sgemm) *sgemm;
static int mode;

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
static dot *row;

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
    if (mode == 2 || mode == 3) local.use_ref = true;
    original_attention(&local, dst);
}

void matrix_init(void) {
    original_attention = dlsym(RTLD_NEXT, "ggml_compute_forward_flash_attn_ext");
    if (!original_attention || original_attention == ggml_compute_forward_flash_attn_ext) abort();
    sgemm = dlsym(RTLD_NEXT, "llamafile_sgemm");
    if (!sgemm || sgemm == llamafile_sgemm) abort();
#ifdef MATRIX_TRACE
    row = dlsym(RTLD_NEXT, "ggml_vec_dot_bf16");
    if (!row || row == ggml_vec_dot_bf16 ||
        ggml_get_type_traits_cpu(GGML_TYPE_BF16)->vec_dot != (ggml_vec_dot_t)ggml_vec_dot_bf16)
        abort();
#endif
}

void matrix_select(int c) {
    mode = c - '0';
    if (mode < 0 || mode > 3) abort();
}

bool llamafile_sgemm(const struct ggml_compute_params *params, int64_t m, int64_t n, int64_t k,
                     const void *a, int64_t lda, const void *b, int64_t ldb,
                     void *c, int64_t ldc, int ta, int tb, int tc) {
    if (ta != GGML_TYPE_BF16 || tb != GGML_TYPE_BF16 || tc != GGML_TYPE_F32)
        return sgemm(params, m, n, k, a, lda, b, ldb, c, ldc, ta, tb, tc);
    if (params->nth != 1 || params->ith || params->use_ref) abort();
    int how = mode == 1 || mode == 2 ? 0 :
              sgemm(params, m, n, k, a, lda, b, ldb, c, ldc, ta, tb, tc);
#ifdef MATRIX_TRACE
    count(m, n, k, lda, ldb, ldc, how);
#endif
    return how != 0;
}
