#define _POSIX_C_SOURCE 200809L
#include "clock.h"
#include "mean_bench.h"
#include <immintrin.h>
#include <string.h>

struct node {
    struct ggml_tensor x, y;
};
static const struct ggml_compute_params p = {.nth = 1};

static void init(struct ggml_tensor *t, float *base, size_t n, size_t m) {
    t->type = GGML_TYPE_F32;
    t->ne[0] = n;
    t->ne[1] = m;
    t->ne[2] = t->ne[3] = 1;
    t->nb[0] = 4;
    t->nb[1] = 4 * n;
    t->nb[2] = t->nb[3] = 4 * n * m;
    t->data = base;
}

// Build descriptors once, outside all trials. This is an operator
// measurement and does not include graph construction or scheduling.
struct node *prepare(float *x, float *y, const uint32_t *sizes, size_t count, size_t words) {
    if (count < 1 || count > 400 || !words || x == y)
        abort();
    struct node *g = calloc(count, sizeof *g);
    if (!g)
        abort();
    for (size_t i = 0; i < count; ++i) {
        size_t n = sizes[2 * i], m = sizes[2 * i + 1];
        if (!n || n > 65536 || !m || m > 1024 || n * m > words)
            abort();
        init(&g[i].x, x, n, m);
        init(&g[i].y, y, n, m);
        g[i].y.op = GGML_OP_RMS_NORM;
        g[i].y.src[0] = &g[i].x;
        const float eps = 1e-6f;
        memcpy(g[i].y.op_params, &eps, sizeof eps);
        x += n * m;
        y += n * m;
        words -= n * m;
    }
    if (words)
        abort();
    return g;
}

void release(struct node *g) { free(g); }

uint64_t measure(MeanOp op, struct node *g, size_t count, size_t reps) {
    if (!reps || reps > (UINT64_C(1) << 36) || !count || count > 400 ||
        (_mm_getcsr() & 0xffc0) != 0x1f80)
        abort();
    uint64_t start = ns();
    for (size_t i = 0; i < reps; ++i)
        for (size_t j = 0; j < count; ++j)
            op(&p, &g[j].y);
    uint64_t elapsed = ns() - start;
    if ((_mm_getcsr() & 0xffc0) != 0x1f80)
        abort();
    return elapsed;
}
