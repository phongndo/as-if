/* Shared controls for the contiguous and paged SmolLM2 experiments. */
#ifndef ASIF_TEST_PAGES_H
#define ASIF_TEST_PAGES_H

#include <math.h>
#include "../../kernels/x86_64/llm_smol.h"

/* An unwritten reference or output must fail even if both copies missed
 * exactly the same slots. The tested inputs require finite FP32 values. */
static float *page_record(size_t n) {
    if (!n || n > SIZE_MAX / sizeof(float)) exit(1);
    float *p = malloc(n * sizeof(float));
    if (!p) exit(1);
    memset(p, 0xff, n * sizeof(float));
    return p;
}

static int page_equal(const float *ref, const float *actual, size_t n) {
    for (size_t i = 0; i < n; ++i)
        if (!isfinite(ref[i])) return 0;
    return !memcmp(ref, actual, n * sizeof(float));
}

/* The expected layout is contiguous [layer,head,time,64]. Independently
 * assemble the page offset, excluding inactive capacity on both sides. */
static int page_cache(const AsIfPagedKVPool *p, const AsIfPagedSeq *s,
                      const float *k, const float *v, size_t stride, size_t live) {
    if (!p->block_size || live > stride || live != s->cur_len ||
        (live + p->block_size - 1) / p->block_size != s->num_blocks ||
        s->num_blocks > ASIF_PAGED_MAX_LOGICAL_BLOCKS) return 0;
    size_t planes = p->n_layers * p->n_heads_kv;
    for (size_t t = 0; t < live; ++t) {
        size_t page = (size_t)s->page_table[t / p->block_size];
        if (page >= p->max_blocks || p->refcount[page] < 1) return 0;
        for (size_t a = 0; a < planes; ++a) {
            size_t flat = (a*stride+t)*64;
            size_t offset = ((page*planes+a)*p->block_size+t%p->block_size)*64;
            if (!page_equal(k+flat, p->K_blocks+offset, 64) ||
                !page_equal(v+flat, p->V_blocks+offset, 64)) return 0;
        }
    }
    return 1;
}

/* Check a unique winner or earliest tie directly, without calling the
 * two production paths' shared argmax. */
static inline int page_greedy(const float *scores, size_t vocab, uint32_t token) {
    if (token >= vocab) return 0;
    for (size_t j = 0; j < vocab; ++j)
        if (!isfinite(scores[j]) || scores[j] > scores[token] ||
            (scores[j] == scores[token] && j < token)) return 0;
    return 1;
}

#endif
