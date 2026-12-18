/* Check column tails, panel boundaries and NaN operand order. */
#define _GNU_SOURCE
#include "../../experiments/matrix/product.h"
#include "ggml-cpu.h"
#include <immintrin.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef ggml_bf16_t bf;
extern void ggml_vec_dot_bf16(int, float *, size_t, bf *, size_t, bf *, size_t, int);
extern void matrix_init(void);
extern void matrix_select(int);

static void row(int k, float *out, const void *a, const void *b) {
    ggml_vec_dot_bf16(k, out, 0, (bf *)a, 0, (bf *)b, 0, 1);
}

static float single(size_t k, const bf *a, const bf *b) {
    __m512 sum = _mm512_setzero_ps();
    for (size_t i = 0; i < k; i += 32) {
        __m512i x = _mm512_loadu_si512(a+i), y = _mm512_loadu_si512(b+i);
        __asm__ volatile ("vdpbf16ps %2,%1,%0" : "+v"(sum) : "v"(x), "v"(y));
    }
    float tree[16];
    _mm512_storeu_ps(tree, sum);
    for (size_t d = 8; d; d /= 2)
        for (size_t i = 0; i < d; ++i)
            __asm__ volatile ("addss %1,%0" : "+x"(tree[i]) : "x"(tree[i+d]));
    return tree[0];
}

static size_t words, products;
static size_t payloads[PACKED_BATCH+1];
static unsigned state = 47;
static bf next(unsigned pattern) {
    state = state * 1664525u + 1013904223u;
    uint16_t x = state >> 16;
    switch (pattern) {
    case 0: x = (x & 0x83ff) | 0x3c00; break;
    case 1: x = (x & 0x807f) | ((x & 0x80) ? 0x1f80 : 0x2000); break;
    case 2: x |= 0x7f80; break;
    }
    return (bf){x};
}

static void test(unsigned pattern, size_t m, size_t n, size_t k) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t stride = 32*page;
    size_t size = 3*stride + 4*page;
    unsigned char *p = mmap(NULL, size, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED || 2*m*k > stride || 2*n*k > stride || m*n*4 > stride) abort();
    unsigned char *left = p+page, *right = left+stride+page, *out = right+stride+page;
    for (int i = 0; i < 3; ++i)
        if (mprotect(left+i*(stride+page), stride, PROT_READ | PROT_WRITE)) abort();
    bf *a = (bf *)(left+stride-2*m*k), *b = (bf *)(right+stride-2*n*k);
    for (size_t i = 0; i < m*k; ++i) a[i] = next(pattern);
    for (size_t i = 0; i < n*k; ++i) b[i] = next(pattern);
    if (mprotect(left, stride, PROT_READ) || mprotect(right, stride, PROT_READ)) abort();
    size_t bytes = m*n*sizeof(float);
    float *c = (float *)(out+stride-bytes);
    float *ref = malloc(bytes);
    if (!ref) abort();
    for (int q = GGML_ROWS; q <= PACKED_BATCH; ++q) {
        if (q >= PLAIN_BATCH && n < 4) continue;
        if (q == GGML_ROWS || q == PLAIN_BATCH) {
            for (size_t j = 0; j < n; ++j)
                for (size_t i = 0; i < m; ++i)
                    if (q == GGML_ROWS) row((int)k, ref+j*m+i, a+i*k, b+j*k);
                    else ref[j*m+i] = single(k, a+i*k, b+j*k);
        }
        memset(out, 0xa5, stride);
        enum matrix_status status = matrix_product(q, row, m, n, k, a, k, b, k, c, m);
        if (status == DECLINE) abort();
        bool nan = false;
        for (size_t i = 0; i < stride-bytes; ++i) if (out[i] != 0xa5) abort();
        for (size_t i = 0; i < m*n; ++i) {
            uint32_t word;
            memcpy(&word, c+i, 4);
            nan |= (word & 0x7fffffff) > 0x7f800000;
            if (memcmp(c+i, ref+i, 4)) {
                uint32_t got, want;
                memcpy(&got, c+i, 4);
                memcpy(&want, ref+i, 4);
                /* In the two intrinsic controls LLVM can exchange the
                 * addends of individual horizontal adds. Count every
                 * changed NaN, even when both are quiet. */
                if (status == REDO && (q == PLAIN_ROWS || q == PLAIN_BATCH) &&
                    (got & 0x7fc00000) == 0x7fc00000 && (want & 0x7fc00000) == 0x7fc00000) {
                    ++payloads[q];
                    continue;
                }
                fprintf(stderr, "pattern %u product %d %zux%zux%zu C[%zu]=%08x want=%08x\n",
                        pattern, q, m, n, k, i, got, want);
                exit(1);
            }
        }
        if ((status == REDO) != (nan && q != GGML_ROWS && q != PACKED_ROWS)) abort();
        words += m*n;
        ++products;
    }
    free(ref);
    if (munmap(p, size)) abort();
}

static void declines(void) {
    unsigned original = _mm_getcsr();
    for (int q = GGML_ROWS; q <= PACKED_BATCH; ++q) {
        for (int i = -1; i <= 65; ++i) {
            if (i != 64 && matrix_product(q, row, 4, 4, i, NULL, i, NULL, i, NULL, 4)) abort();
            if ((i <= 0 || i%4) && matrix_product(q, row, i, 4, 64, NULL, 64, NULL, 64, NULL, i)) abort();
        }
        for (int n = -1; n < (q >= PLAIN_BATCH ? 4 : 2); ++n)
            if (matrix_product(q, row, 4, n, 64, NULL, 64, NULL, 64, NULL, 4)) abort();
        if (matrix_product(q, row, 4, 4, 64, NULL, 65, NULL, 64, NULL, 4) ||
            matrix_product(q, row, 4, 4, 64, NULL, 64, NULL, 63, NULL, 4) ||
            matrix_product(q, row, 4, 4, 64, NULL, 64, NULL, 64, NULL, 5)) abort();
        for (unsigned bit = 6; bit < 16; ++bit) {
            _mm_setcsr(original ^ (1u << bit));
            if (matrix_product(q, row, 4, 4, 64, NULL, 64, NULL, 64, NULL, 4)) abort();
            _mm_setcsr(original);
        }
    }
}

/* Two NaN products among zeros. Print a compact witness of an operand
 * swap, if this build has one. Every guarded comparison must still pass. */
static void priorities(void) {
    struct ggml_context *ctx = ggml_init((struct ggml_init_params){.mem_size = 1<<20});
    if (!ctx) abort();
    struct ggml_tensor *a = ggml_new_tensor_2d(ctx, GGML_TYPE_BF16, 64, 4);
    struct ggml_tensor *b = ggml_new_tensor_2d(ctx, GGML_TYPE_BF16, 64, 4);
    struct ggml_tensor *c = ggml_mul_mat(ctx, a, b);
    struct ggml_cgraph *g = ggml_new_graph_custom(ctx, 16, false);
    ggml_build_forward_expand(g, c);
    memset(b->data, 0, 4*64*2);
    bool seen = false;
    for (unsigned r = 0; r < 4; ++r) {
        for (unsigned d = 2; d < 32; d *= 2) {
            memset(a->data, 0, 4*64*2);
            ((bf *)a->data)[64*r].bits = 0x7fc1;
            ((bf *)a->data)[64*r+d].bits = 0x7fc2;
            matrix_select('0');
            if (ggml_graph_compute_with_ctx(ctx, g, 1) != GGML_STATUS_SUCCESS) abort();
            uint32_t raw[16], want[16];
            float out[16];
            memcpy(want, c->data, sizeof want);
            if (matrix_product(PACKED_BATCH, NULL, 4, 4, 64, a->data, 64, b->data, 64, out, 4)
                != REDO) abort();
            memcpy(raw, out, sizeof raw);
            for (unsigned j = 0; j < 4; ++j) {
                unsigned i = j*4+r;
                if (raw[i] != 0x7fc10000 || (want[i] != raw[i] && want[i] != 0x7fc20000)) abort();
                if (!seen && raw[i] != want[i]) {
                    printf("4x4x64 A[%u,0]=7fc1 A[%u,%u]=7fc2 otherwise zero: "
                           "C[%u,%u] stock=%08x unguarded=%08x\n", r, r, d, j, r, want[i], raw[i]);
                    seen = true;
                }
            }
            matrix_select('8');
            memset(c->data, 0xaa, sizeof want);
            if (ggml_graph_compute_with_ctx(ctx, g, 1) != GGML_STATUS_SUCCESS ||
                memcmp(want, c->data, sizeof want)) abort();
        }
    }
    ggml_free(ctx);
}

/* Exercise the actual batched dispatch with a regular ggml threadpool.
 * A per-output oracle with one fixed NaN order cannot establish which
 * operand priority the compiler chose for every upstream tile shape. */
static void graph(void) {
    size_t total = 0, differences = 0;
    const int cols[] = {4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 41, 64, 128};
    const int lengths[] = {64, 576, 1536};
    ggml_cpu_init();
    matrix_init();
    priorities();
    for (int m = 4; m <= 16; m *= 2)
        for (size_t j = 0; j < sizeof cols/sizeof *cols; ++j)
            for (size_t l = 0; l < sizeof lengths/sizeof *lengths; ++l) {
                int n = cols[j], k = lengths[l];
                struct ggml_context *ctx = ggml_init((struct ggml_init_params){.mem_size = 4<<20});
                if (!ctx) abort();
                struct ggml_tensor *a = ggml_new_tensor_2d(ctx, GGML_TYPE_BF16, k, m);
                struct ggml_tensor *b = ggml_new_tensor_2d(ctx, GGML_TYPE_BF16, k, n);
                struct ggml_tensor *c = ggml_mul_mat(ctx, a, b);
                if (c->type != GGML_TYPE_F32 || c->ne[0] != m || c->ne[1] != n) abort();
                struct ggml_cgraph *g = ggml_new_graph_custom(ctx, 16, false);
                ggml_build_forward_expand(g, c);
                float out[16*128], stock[16*128];
                for (unsigned p = 0; p < 4; ++p) {
                    for (int i = 0; i < m*k; ++i) ((bf *)a->data)[i] = next(p);
                    for (int i = 0; i < n*k; ++i) ((bf *)b->data)[i] = next(p);
                    matrix_select('0');
                    if (ggml_graph_compute_with_ctx(ctx, g, 1) != GGML_STATUS_SUCCESS) abort();
                    memcpy(stock, c->data, m*n*4);
                    enum matrix_status s = matrix_product(PACKED_BATCH, NULL, m, n, k, a->data, k,
                                                          b->data, k, out, m);
                    if (s == DECLINE) abort();
                    for (int i = 0; i < m*n; ++i) {
                        uint32_t x, y;
                        memcpy(&x, (float *)c->data+i, 4);
                        memcpy(&y, out+i, 4);
                        if (x != y) {
                            if (!differences)
                                printf("first stock/packed mismatch %dx%dx%d p=%u i=%d %08x %08x\n",
                                       m, n, k, p, i, x, y);
                            if ((x & 0x7fc00000) != 0x7fc00000 || (y & 0x7fc00000) != 0x7fc00000)
                                abort();
                            if (s != REDO) abort();
                            ++differences;
                        }
                        ++total;
                    }
                    for (int mode = '8'; mode <= '9'; ++mode) {
                        matrix_select(mode);
                        memset(c->data, 0xaa, m*n*4);
                        if (ggml_graph_compute_with_ctx(ctx, g, 1) != GGML_STATUS_SUCCESS ||
                            memcmp(stock, c->data, m*n*4)) abort();
                    }
                    matrix_select('1');
                    if (ggml_graph_compute_with_ctx(ctx, g, 1) != GGML_STATUS_SUCCESS) abort();
                    memcpy(stock, c->data, m*n*4);
                    for (int mode = '4'; mode <= '7'; ++mode) {
                        matrix_select(mode);
                        memset(c->data, 0xaa, m*n*4);
                        if (ggml_graph_compute_with_ctx(ctx, g, 1) != GGML_STATUS_SUCCESS ||
                            memcmp(stock, c->data, m*n*4)) abort();
                    }
                }
                ggml_free(ctx);
            }
    printf("ggml graph: %zu outputs × 6 modes exact, %zu quiet NaNs changed before fallback\n",
           total, differences);
}

int main(void) {
    if (!__builtin_cpu_supports("avx512bf16") || (_mm_getcsr() & 0xffc0) != 0x1f80) return 2;
    declines();
    const size_t lengths[] = {64, 128, 192, 576, 1536};
    for (unsigned p = 0; p < 4; ++p)
        for (size_t i = 0; i < sizeof lengths / sizeof *lengths; ++i)
            for (size_t n = 2; n <= 17; ++n)
                for (size_t m = 4; m <= 20; m += 4)
                    test(p, m, n, lengths[i]);
    printf("matrix: %zu products, %zu outputs checked, packed paths exact including NaN payloads\n",
           products, words);
    printf("quiet NaN word differences in plain row/batch controls: %zu/%zu\n",
           payloads[PLAIN_ROWS], payloads[PLAIN_BATCH]);
    graph();
}
