/* Check column tails, panel boundaries and NaN operand order. */
#define _GNU_SOURCE
#include "../../benchmarks/matrix.h"
#include "../../experiments/matrix/product.h"
#include "dot_text.h"
#include "fixed_text.h"
#include "ggml_text.h"
#include "ggml-cpu.h"
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "matrix_cases.h"

typedef ggml_bf16_t bf;
extern void ggml_vec_dot_bf16(int, float *, size_t, bf *, size_t, bf *, size_t, int);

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
static size_t payloads[PRODUCT_COUNT], accepted[PRODUCT_COUNT], rejected[PRODUCT_COUNT];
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

static void test(unsigned pattern, size_t m, size_t n, size_t k, unsigned layout) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t stride = (m > 40 ? 64 : 32)*page;
    size_t size = 3*stride + 4*page;
    unsigned char *p = mmap(NULL, size, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED || 2*m*k > stride || 2*n*k > stride || m*n*4 > stride) abort();
    unsigned char *left = p+page, *right = left+stride+page, *out = right+stride+page;
    for (int i = 0; i < 3; ++i)
        if (mprotect(left+i*(stride+page), stride, PROT_READ | PROT_WRITE)) abort();
    bf *a = (bf *)(left+stride-2*m*k), *b = (bf *)(right+stride-2*n*k);
    if (layout == 1) { a = (bf *)(left+2); b = (bf *)(right+62); }
    if (layout == 2) { a = b = (bf *)(left+stride-2*(m > n ? m : n)*k); }
    for (size_t i = 0; i < m*k; ++i) a[i] = next(pattern);
    for (size_t i = 0; i < n*k; ++i) b[i] = next(pattern);
    if (mprotect(left, stride, PROT_READ) || mprotect(right, stride, PROT_READ)) abort();
    size_t bytes = m*n*sizeof(float);
    float *c = (float *)(layout == 1 ? out+4 : out+stride-bytes);
    if (layout == 1 && ((uintptr_t)a%64 != 2 || (uintptr_t)b%64 != 62 ||
                        (uintptr_t)c%64 != 4)) abort();
    float *dual = malloc(2*bytes);
    if (!dual) abort();
    float *batch = dual + m*n;
    for (size_t j = 0; j < n; ++j)
        for (size_t i = 0; i < m; ++i) {
            row((int)k, dual+j*m+i, a+i*k, b+j*k);
            batch[j*m+i] = single(k, a+i*k, b+j*k);
        }
    for (int h = 0; h < PRODUCT_COUNT; ++h) {
        struct trial t = trials[h];
        enum product q = t.q;
        if (!accepts(t, m, n, k)) {
            if (matrix_product(q, row, m, n, k, NULL, k, NULL, k, NULL, m) != DECLINE) abort();
            ++rejected[q];
            continue;
        }
        float *ref = t.kind == STOCK_CHAIN ? batch : dual;
        memset(out, 0xa5, stride);
        for (size_t i = 0; i < bytes; ++i)
            ((unsigned char *)c)[i] = ~((unsigned char *)ref)[i];
        enum matrix_status status = matrix_product(q, row, m, n, k, a, k, b, k, c, m);
        if (status == DECLINE) abort();
        ++accepted[q];
        bool nan = false;
        size_t begin = (unsigned char *)c-out;
        for (size_t i = 0; i < begin; ++i) if (out[i] != 0xa5) abort();
        for (size_t i = begin+bytes; i < stride; ++i) if (out[i] != 0xa5) abort();
        for (size_t i = 0; i < m*n; ++i) {
            uint32_t word;
            memcpy(&word, c+i, 4);
            nan |= (word & 0x7fffffff) > 0x7f800000;
            if (memcmp(c+i, ref+i, 4)) {
                uint32_t got, want;
                memcpy(&got, c+i, 4);
                memcpy(&want, ref+i, 4);
                /* In the separate-tree controls LLVM can exchange the
                 * addends of individual horizontal adds. Count every
                 * changed NaN, even when both are quiet. */
                if (status == REDO && (t.kind == GUARDED_DUAL || strchr("9RT", t.mode)) &&
                    (got & 0x7fc00000) == 0x7fc00000 && (want & 0x7fc00000) == 0x7fc00000) {
                    ++payloads[q];
                    continue;
                }
                fprintf(stderr, "pattern %u product %d %zux%zux%zu C[%zu]=%08x want=%08x\n",
                        pattern, q, m, n, k, i, got, want);
                exit(1);
            }
        }
        if ((status == REDO) != (nan && t.kind != DUAL)) abort();
        words += m*n;
        ++products;
    }
    free(dual);
    if (munmap(p, size)) abort();
}

static void declines(void) {
    unsigned original = _mm_getcsr();
    if (matrix_product((enum product)-1, row, 4, 4, 64, NULL, 64, NULL, 64, NULL, 4) ||
        matrix_product(PRODUCT_COUNT, row, 4, 4, 64, NULL, 64, NULL, 64, NULL, 4) ||
        matrix_product(GGML_ONE, NULL, 4, 1, 64, NULL, 64, NULL, 64, NULL, 4) ||
        matrix_product(GGML_ROWS, NULL, 4, 4, 64, NULL, 64, NULL, 64, NULL, 4)) abort();
    bool seen[PRODUCT_COUNT] = {0};
    for (int h = 0; h < PRODUCT_COUNT; ++h) {
        struct trial t = trials[h];
        enum product q = t.q;
        int m = t.r, n = t.c;
        if (seen[q] || !accepts(t, m, n, 64)) abort();
        seen[q] = true;
        for (int i = -1; i <= 65; ++i) {
            if (i != 64 && matrix_product(q, row, m, n, i, NULL, i, NULL, i, NULL, m)) abort();
            if ((i <= 0 || i%m) && matrix_product(q, row, i, n, 64, NULL, 64, NULL, 64, NULL, i)) abort();
        }
        for (int j = -1; j < n; ++j)
            if (matrix_product(q, row, m, j, 64, NULL, 64, NULL, 64, NULL, m)) abort();
        if (matrix_product(q, row, m, n, 64, NULL, 65, NULL, 64, NULL, m) ||
            matrix_product(q, row, m, n, 64, NULL, 64, NULL, 63, NULL, m) ||
            matrix_product(q, row, m, n, 64, NULL, 64, NULL, 64, NULL, m+1)) abort();
        const int64_t big = INT64_C(1)<<31, k = big-128;
        if (matrix_product(q, row, big*m, n, 64, NULL, 64, NULL, 64, NULL, big*m) ||
            matrix_product(q, row, m, big, 64, NULL, 64, NULL, 64, NULL, m) ||
            matrix_product(q, row, m, n, k, NULL, k, NULL, k, NULL, m)) abort();
        for (unsigned bit = 6; bit < 16; ++bit) {
            _mm_setcsr(original ^ (1u << bit));
            if (matrix_product(q, row, m, n, 64, NULL, 64, NULL, 64, NULL, m)) abort();
            _mm_setcsr(original);
        }
    }
}

/* Three nonzero lanes: +2^24, 1 and -2^24. Only adding the first two
 * before the third loses the 1. The 8,4,2,1 tree pairs the two indices
 * with the longest common suffix of low bits. Probe every ordered triple
 * in each chain. This catches reassociation even without a NaN. */
static void trees(void) {
    size_t zeros = 0, ones = 0;
    for (unsigned chain = 0; chain < 2; ++chain)
        for (unsigned x = 0; x < 16; ++x)
            for (unsigned y = 0; y < 16; ++y)
                for (unsigned z = 0; z < 16; ++z) {
                    if (x == y || y == z || x == z) continue;
                    bf a[12*64] = {0}, b[12*64] = {0};
                    for (unsigned i = 0; i < 12; ++i) {
                        unsigned o = 64*i+32*chain;
                        a[o+2*x].bits = b[o+2*x].bits = 0x4580;
                        a[o+2*y].bits = b[o+2*y].bits = 0x3f80;
                        a[o+2*z].bits = 0xc580;
                        b[o+2*z].bits = 0x4580;
                    }
                    bool lost = __builtin_ctz(x^y) > __builtin_ctz(x^z);
                    uint32_t want = lost ? 0 : 0x3f800000;
                    for (int h = 0; h < PRODUCT_COUNT; ++h) {
                        struct trial t = trials[h];
                        enum product q = t.q;
                        int m = t.r, n = t.c == 1 ? 1 : t.c == 6 ? 6 : 4;
                        float c[48];
                        if (matrix_product(q, row, m, n, 64, a, 64, b, 64, c, m) != READY) abort();
                        for (int i = 0; i < m*n; ++i)
                            if (memcmp(c+i, &want, 4)) {
                                fprintf(stderr, "tree: path=%d chain=%u triple=%u,%u,%u lane=%d\n",
                                        q, chain, x, y, z, i);
                                abort();
                            }
                    }
                    zeros += lost;
                    ones += !lost;
                }
    if (zeros != 2240 || ones != 4480) abort();
    printf("trees: %zu ordered triples per path (%zu zeros, %zu ones), %d paths\n",
           zeros+ones, zeros, ones, PRODUCT_COUNT);
}

static uint64_t finished[256], redone[256];

/* Check the actual interposed route, including which reference overwrote
 * all provisional words. The guard build poisons C immediately before REDO. */
static void route(unsigned char mode, const float *want, size_t words) {
    struct matrix_stats s = matrix_counts();
    bool batch = mode == '8' || mode == '9';
    bool nan = false;
    for (size_t i = 0; i < words; ++i) {
        uint32_t word;
        memcpy(&word, want+i, 4);
        nan |= (word & 0x7fffffff) > 0x7f800000;
    }
    bool redo = nan && (batch || mode == '6');
    if (s.redo != redo || s.ready != !redo || s.words != (redo ? 0 : words) ||
        s.rows != (redo && !batch) || s.batch != (redo && batch)) abort();
    finished[mode] += s.ready;
    redone[mode] += s.redo;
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
            if (matrix_counts().redo != 1 || matrix_counts().batch != 1) abort();
        }
    }
    ggml_free(ctx);
}

/* A 6x4 tile fits, but ggml declines its one-chain path for m=6.
 * A pair of opposite products of magnitude 2^24 cancels before adding
 * the unit in the row order. A single chain loses that unit first. */
static void order_guard(void) {
    struct ggml_context *ctx = ggml_init((struct ggml_init_params){.mem_size = 1<<20});
    if (!ctx) abort();
    struct ggml_tensor *a = ggml_new_tensor_2d(ctx, GGML_TYPE_BF16, 64, 6);
    struct ggml_tensor *b = ggml_new_tensor_2d(ctx, GGML_TYPE_BF16, 64, 4);
    struct ggml_tensor *c = ggml_mul_mat(ctx, a, b);
    struct ggml_cgraph *g = ggml_new_graph_custom(ctx, 16, false);
    ggml_build_forward_expand(g, c);
    bf *x = a->data, *y = b->data;
    memset(x, 0, 6*64*sizeof *x);
    memset(y, 0, 4*64*sizeof *y);
    x[0].bits = y[0].bits = y[2].bits = 0x4580;
    x[2].bits = 0xc580;
    x[32].bits = y[32].bits = 0x3f80;
    float one = single(64, x, y);
    uint32_t z;
    memcpy(&z, &one, 4);
    if (z) abort();
    const uint32_t want[24] = {0x3f800000};
    for (const char *p = "0QT"; *p; ++p) {
        matrix_select(*p);
        memset(c->data, 0xff, sizeof want);
        if (ggml_graph_compute_with_ctx(ctx, g, 1) != GGML_STATUS_SUCCESS) abort();
        struct matrix_stats s = matrix_counts();
        if (memcmp(c->data, want, sizeof want) || s.rows != 1 || s.batch || s.ready || s.redo) {
            fprintf(stderr, "6x4x64 mode %c: C[0]=%a expected 1, rows=%" PRIu64
                    " batch=%" PRIu64 " ready=%" PRIu64 "\n",
                    *p, (double)*(float *)c->data, s.rows, s.batch, s.ready);
            abort();
        }
    }
    puts("6x4x64: one chain gives 0, stock declines and returns 1; both 6x4 controls declined");
    ggml_free(ctx);
}

/* Exercise the actual batched dispatch with a regular ggml threadpool.
 * A per-output oracle with one fixed NaN order cannot establish which
 * operand priority the compiler chose for every upstream tile shape. */
static void graph(void) {
    size_t total = 0, differences = 0;
    const int cols[] = {4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 41, 64, 128};
    const int lengths[] = {64, 576, 1536};
    const char modes[] = "4567A89";
    /* Freeze the initial graph corpus independently of additions to test().
     * The first study advanced seed 47 through 17,172,480 input words. */
    state = 0xe7b3082f;
    ggml_cpu_init();
    matrix_init();
    order_guard();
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
                        route(mode, stock, m*n);
                    }
                    matrix_select('1');
                    if (ggml_graph_compute_with_ctx(ctx, g, 1) != GGML_STATUS_SUCCESS) abort();
                    memcpy(stock, c->data, m*n*4);
                    for (unsigned h = 0; modes[h] != '8'; ++h) {
                        int mode = modes[h];
                        matrix_select(mode);
                        memset(c->data, 0xaa, m*n*4);
                        if (ggml_graph_compute_with_ctx(ctx, g, 1) != GGML_STATUS_SUCCESS ||
                            memcmp(stock, c->data, m*n*4)) abort();
                        route(mode, stock, m*n);
                    }
                }
                ggml_free(ctx);
            }
    for (const char *p = modes; *p; ++p) {
        unsigned mode = (unsigned)*p;
        if (!finished[mode] || finished[mode]+redone[mode] != 468 ||
            (!!redone[mode] != !!strchr("689", *p))) abort();
        printf("ggml mode %c: %" PRIu64 " ready, %" PRIu64 " recomputed\n",
               *p, finished[mode], redone[mode]);
    }
    if (total != 106848) abort();
    printf("ggml graph: %zu outputs × 7 modes exact, %zu quiet NaNs changed before fallback\n",
           total, differences);
}

/* Separate from the original corpus, so its input stream and counts are
 * unchanged. Force each eligible and ineligible dispatch through real
 * ggml, including unsupported pitches and row or column remainders. */
static void more_graphs(void) {
    const int rows[] = {4, 6, 8, 12, 24};
    const int cols[] = {1,2,3,4,5,6,7,8,9,10,11,12,13,41,63,64,65};
    const int lengths[] = {64,128,576,1536};
    size_t total = 0, skipped[PRODUCT_COUNT] = {0};
    state = 0xb60fe177;
    for (size_t r = 0; r < sizeof rows/sizeof *rows; ++r)
        for (size_t j = 0; j < sizeof cols/sizeof *cols; ++j)
            for (size_t l = 0; l < sizeof lengths/sizeof *lengths; ++l) {
                int m = rows[r], n = cols[j], k = lengths[l];
                struct ggml_context *ctx = ggml_init((struct ggml_init_params){.mem_size = 4<<20});
                if (!ctx) abort();
                struct ggml_tensor *a = ggml_new_tensor_2d(ctx, GGML_TYPE_BF16, k, m);
                struct ggml_tensor *b = ggml_new_tensor_2d(ctx, GGML_TYPE_BF16, k, n);
                struct ggml_tensor *c = ggml_mul_mat(ctx, a, b);
                if (c->type != GGML_TYPE_F32 || c->ne[0] != m || c->ne[1] != n) abort();
                struct ggml_cgraph *g = ggml_new_graph_custom(ctx, 16, false);
                ggml_build_forward_expand(g, c);
                uint32_t ref[2][24*65];
                for (unsigned pattern = 0; pattern < 4; ++pattern) {
                    for (int i = 0; i < m*k; ++i) ((bf *)a->data)[i] = next(pattern);
                    for (int i = 0; i < n*k; ++i) ((bf *)b->data)[i] = next(pattern);
                    bool nan[2] = {0};
                    for (int p = 0; p < 2; ++p) {
                        matrix_select('0'+p);
                        if (ggml_graph_compute_with_ctx(ctx, g, 1) != GGML_STATUS_SUCCESS) abort();
                        memcpy(ref[p], c->data, 4*m*n);
                        for (int i = 0; i < m*n; ++i)
                            nan[p] |= (ref[p][i] & 0x7fffffff) > 0x7f800000;
                    }
                    for (int h = 0; h < PRODUCT_COUNT; ++h) {
                        struct trial t = trials[h];
                        if (t.mode < 'B') continue;
                        int p = t.kind != STOCK_CHAIN;
                        bool run = accepts(t, m, n, k);
                        bool redo = run && nan[p] && t.kind != DUAL;
                        bool ready = run && !redo;
                        bool batch = !ready && !p && n >= 2 && m%4 == 0;
                        matrix_select(t.mode);
                        for (int i = 0; i < m*n; ++i) {
                            uint32_t poison = ~ref[p][i];
                            memcpy((float *)c->data+i, &poison, 4);
                        }
                        if (ggml_graph_compute_with_ctx(ctx, g, 1) != GGML_STATUS_SUCCESS) abort();
                        struct matrix_stats s = matrix_counts();
                        if (s.ready != ready || s.redo != redo || s.batch != batch ||
                            s.rows != (!ready && !batch) || s.words != (ready ? (uint64_t)m*n : 0) ||
                            memcmp(c->data, ref[p], 4*m*n)) {
                            fprintf(stderr, "graph %c %dx%dx%d pattern=%u expected ready=%d "
                                    "redo=%d batch=%d; saw %" PRIu64 "/%" PRIu64 "/%" PRIu64 "\n",
                                    t.mode, m, n, k, pattern, ready, redo, batch, s.ready, s.redo, s.batch);
                            abort();
                        }
                        finished[(unsigned)t.mode] += s.ready;
                        redone[(unsigned)t.mode] += s.redo;
                        skipped[t.q] += !run;
                    }
                    total += m*n;
                }
                ggml_free(ctx);
            }
    for (int h = 0; h < PRODUCT_COUNT; ++h) {
        struct trial t = trials[h];
        unsigned mode = (unsigned)t.mode;
        if (mode < 'B') continue;
        if (!finished[mode] || !skipped[t.q] || (!!redone[mode] != (t.kind != DUAL)) ||
            finished[mode]+redone[mode]+skipped[t.q] != 1360) abort();
        printf("ggml mode %c: %" PRIu64 " ready, %" PRIu64 " recomputed, %zu declined\n",
               mode, finished[mode], redone[mode], skipped[t.q]);
    }
    if (total != 279936) abort();
    printf("ggml graph extension: %zu outputs × 20 modes exact\n", total);
}

int main(int argc, char **argv) {
    if (argc == 3 && !strcmp(argv[1], "--text")) {
        if (!strcmp(argv[2], "ggml_vec_dot_bf16")) return dump_ggml_dot();
        int rc = dump_dot_tile(argv[2]);
        return rc == 2 ? dump_fixed_tile(argv[2]) : rc;
    }
    if (argc != 1) return 2;
    if (!__builtin_cpu_supports("avx512bf16") || (_mm_getcsr() & 0xffc0) != 0x1f80) return 2;
    declines();
    trees();
    const size_t lengths[] = {64, 128, 192, 576, 1024, 1088, 1536};
    for (unsigned p = 0; p < 4; ++p)
        for (size_t i = 0; i < sizeof lengths / sizeof *lengths; ++i)
            for (size_t n = 2; n <= 17; ++n)
                for (size_t m = 4; m <= 20; m += 4)
                    for (unsigned layout = 0; layout < 3; ++layout)
                        test(p, m, n, lengths[i], layout);
    const size_t rows[] = {1,4,6,8,12,18,24,30,36,48,60};
    const size_t extra[] = {64,128,576,1088,1536};
    for (unsigned p = 0; p < 4; ++p)
        for (size_t i = 0; i < sizeof extra/sizeof *extra; ++i)
            for (size_t n = 1; n <= 13; ++n)
                for (size_t r = 0; r < sizeof rows/sizeof *rows; ++r) {
                    size_t m = rows[r];
                    if (m%4 == 0 && m <= 20 && n >= 2) continue;
                    for (unsigned layout = 0; layout < 3; ++layout)
                        test(p, m, n, extra[i], layout);
                }
    size_t declined = 0;
    for (int h = 0; h < PRODUCT_COUNT; ++h) {
        struct trial t = trials[h];
        enum product q = t.q;
        if (!accepted[q] || !rejected[q] || accepted[q]+rejected[q] != 13140) abort();
        declined += rejected[q];
        printf("mode %c: %zu accepted, %zu declined, %zu provisional NaN differences\n",
               t.mode, accepted[q], rejected[q], payloads[q]);
    }
    if (products != 124848 || words != 24223068 || declined != 216792) abort();
    printf("matrix: %zu products, %zu outputs, %zu declines; packed paths matched their fixed-order oracles\n",
           products, words, declined);
    graph();
    more_graphs();
}
