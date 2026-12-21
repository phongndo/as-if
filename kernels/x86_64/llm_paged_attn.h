/* Sequentially managed KV pages. A request has one owner during
 * append, fork or release. Readers may use its initialized live prefix.
 * The attention loop visits logical positions in contiguous order.
 * AsIf/Optimizations/PagedAttention.lean models selected lookup and
 * reduction properties. It does not verify these C allocations or copies.
 */
#ifndef AS_IF_LLM_PAGED_ATTN_H
#define AS_IF_LLM_PAGED_ATTN_H

#include "llm_transformer.h"
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#pragma STDC FP_CONTRACT OFF

enum { ASIF_PAGED_MAX_LOGICAL_BLOCKS = 256 };

typedef struct {
    size_t n_layers;
    size_t n_heads_kv;
    size_t block_size;      /* tokens per physical KV page (e.g. 4, 8, 16, 32) */
    size_t max_blocks;      /* total physical pages in pool */
    size_t block_floats;    /* floats per physical page (per K or V): n_layers * n_heads_kv * B * 64 */
    size_t allocated_blocks;
    float *K_blocks;        /* [max_blocks][n_layers][n_heads_kv][block_size][64] */
    float *V_blocks;        /* [max_blocks][n_layers][n_heads_kv][block_size][64] */
    int32_t *refcount;      /* [max_blocks]: 0 = free, 1 = private, >1 = shared CoW */
    int32_t *free_order;    /* allocation order (can be scrambled to test fragmentation!) */
    size_t free_cursor;
} AsIfPagedKVPool;

typedef struct {
    int32_t page_table[ASIF_PAGED_MAX_LOGICAL_BLOCKS];
    size_t num_blocks;
    size_t cur_len;
} AsIfPagedSeq;

static inline int asif_paged_pool_init(AsIfPagedKVPool *P,
                                       size_t n_layers,
                                       size_t n_heads_kv,
                                       size_t block_size,
                                       size_t max_blocks,
                                       int scramble_alloc) {
    memset(P, 0, sizeof(*P));
    if (!n_layers || !n_heads_kv || !block_size || !max_blocks ||
        max_blocks > INT32_MAX ||
        n_layers > SIZE_MAX / sizeof(float) / 64 / n_heads_kv / block_size / max_blocks)
        return -1;
    P->n_layers = n_layers;
    P->n_heads_kv = n_heads_kv;
    P->block_size = block_size;
    P->max_blocks = max_blocks;
    P->block_floats = n_layers * n_heads_kv * block_size * 64u;
    size_t bytes = max_blocks * P->block_floats * sizeof(float);
    if (posix_memalign((void **)&P->K_blocks, 64, bytes) != 0 ||
        posix_memalign((void **)&P->V_blocks, 64, bytes) != 0) {
        free(P->K_blocks); free(P->V_blocks);
        memset(P, 0, sizeof(*P));
        return -1;
    }
    memset(P->K_blocks, 0, bytes);
    memset(P->V_blocks, 0, bytes);
    P->refcount = (int32_t *)calloc(max_blocks, sizeof(int32_t));
    P->free_order = (int32_t *)malloc(max_blocks * sizeof(int32_t));
    if (!P->refcount || !P->free_order) {
        free(P->K_blocks); free(P->V_blocks); free(P->refcount); free(P->free_order);
        memset(P, 0, sizeof(*P));
        return -1;
    }
    for (size_t i = 0; i < max_blocks; i++) P->free_order[i] = (int32_t)i;
    if (scramble_alloc && max_blocks > 1u) {
        /* Deterministic Fisher-Yates shuffle to simulate extreme physical fragmentation */
        uint32_t rng = 0x9e3779b9u;
        for (size_t i = max_blocks - 1u; i > 0; i--) {
            rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
            size_t j = (size_t)(rng % (uint32_t)(i + 1u));
            int32_t tmp = P->free_order[i];
            P->free_order[i] = P->free_order[j];
            P->free_order[j] = tmp;
        }
    }
    return 0;
}

static inline void asif_paged_pool_free(AsIfPagedKVPool *P) {
    free(P->K_blocks);
    free(P->V_blocks);
    free(P->refcount);
    free(P->free_order);
    memset(P, 0, sizeof(*P));
}

static inline int32_t asif_paged_alloc_block(AsIfPagedKVPool *P) {
    for (size_t tries = 0; tries < P->max_blocks; tries++) {
        size_t idx = (P->free_cursor + tries) % P->max_blocks;
        int32_t phys = P->free_order[idx];
        if (P->refcount[phys] == 0) {
            P->refcount[phys] = 1;
            P->allocated_blocks++;
            P->free_cursor = (idx + 1u) % P->max_blocks;
            return phys;
        }
    }
    return -1;
}

static inline void asif_paged_seq_init(AsIfPagedSeq *S) {
    for (size_t i = 0; i < ASIF_PAGED_MAX_LOGICAL_BLOCKS; i++) S->page_table[i] = -1;
    S->num_blocks = 0;
    S->cur_len = 0;
}

static inline void asif_paged_seq_release(AsIfPagedKVPool *P, AsIfPagedSeq *S) {
    for (size_t b = 0; b < S->num_blocks; b++) {
        int32_t phys = S->page_table[b];
        if (phys >= 0 && P->refcount[phys] > 0) {
            P->refcount[phys]--;
            if (P->refcount[phys] == 0) P->allocated_blocks--;
        }
        S->page_table[b] = -1;
    }
    S->num_blocks = 0;
    S->cur_len = 0;
}

/* Pointer to token slot `off` inside physical block `phys`, layer `l`, KV head `kvh`. */
static inline float *asif_paged_slot_ptr(float *base, const AsIfPagedKVPool *P,
                                         int32_t phys, size_t layer, size_t kvh, size_t off) {
    size_t idx = (((size_t)phys * P->n_layers + layer) * P->n_heads_kv + kvh) * P->block_size + off;
    return base + idx * 64u;
}

/* Ensure logical block `lb` is allocated and privately writable (refcount == 1).
 * Performs Copy-on-Write split automatically if `refcount > 1`. */
static inline int asif_paged_ensure_writable_block(AsIfPagedKVPool *P, AsIfPagedSeq *S, size_t lb) {
    if (lb > S->num_blocks || lb >= ASIF_PAGED_MAX_LOGICAL_BLOCKS) return -1;
    if (lb >= S->num_blocks || S->page_table[lb] < 0) {
        int32_t phys = asif_paged_alloc_block(P);
        if (phys < 0) return -1;
        S->page_table[lb] = phys;
        if (lb + 1u > S->num_blocks) S->num_blocks = lb + 1u;
        return 0;
    }
    int32_t old_phys = S->page_table[lb];
    if (P->refcount[old_phys] > 1) {
        int32_t new_phys = asif_paged_alloc_block(P);
        if (new_phys < 0) return -1;
        memcpy(P->K_blocks + (size_t)new_phys * P->block_floats,
               P->K_blocks + (size_t)old_phys * P->block_floats,
               P->block_floats * sizeof(float));
        memcpy(P->V_blocks + (size_t)new_phys * P->block_floats,
               P->V_blocks + (size_t)old_phys * P->block_floats,
               P->block_floats * sizeof(float));
        P->refcount[old_phys]--;
        S->page_table[lb] = new_phys;
    }
    return 0;
}

/* The destination must be fresh or released. Validate the whole live
 * prefix before changing any reference counts. Retained slots after
 * prefix_len in a partial page are not part of the child's live state. */
static inline int asif_paged_fork_prefix(AsIfPagedKVPool *P,
                                         AsIfPagedSeq *dst,
                                         const AsIfPagedSeq *src,
                                         size_t prefix_len) {
    if (dst == src || prefix_len > src->cur_len || !P->block_size) return -1;
    size_t n_blocks = prefix_len / P->block_size + (prefix_len % P->block_size != 0);
    if (n_blocks > src->num_blocks || n_blocks > ASIF_PAGED_MAX_LOGICAL_BLOCKS) return -1;
    for (size_t b = 0; b < n_blocks; b++) {
        int32_t phys = src->page_table[b];
        if (phys < 0 || (size_t)phys >= P->max_blocks ||
            P->refcount[phys] < 1 || P->refcount[phys] == INT32_MAX) return -1;
    }
    asif_paged_seq_init(dst);
    for (size_t b = 0; b < n_blocks; b++) {
        int32_t phys = src->page_table[b];
        dst->page_table[b] = phys;
        P->refcount[phys]++;
    }
    dst->num_blocks = n_blocks;
    dst->cur_len = prefix_len;
    return 0;
}

/* Write one token's K/V across all KV heads for layer `layer` at logical position `pos`.
 * Caller must call `asif_paged_ensure_writable_block(P, S, pos / P->block_size)` once
 * before writing layers 0..n_layers-1 for that token position! */
static inline void asif_paged_write_kv_layer(AsIfPagedKVPool *P,
                                             const AsIfPagedSeq *S,
                                             size_t layer,
                                             size_t pos,
                                             const float *k_row,
                                             const float *v_row) {
    int32_t phys = S->page_table[pos / P->block_size];
    size_t off = pos % P->block_size;
    for (size_t kh = 0; kh < P->n_heads_kv; kh++) {
        memcpy(asif_paged_slot_ptr(P->K_blocks, P, phys, layer, kh, off),
               k_row + kh * 64u, 64u * sizeof(float));
        memcpy(asif_paged_slot_ptr(P->V_blocks, P, phys, layer, kh, off),
               v_row + kh * 64u, 64u * sizeof(float));
    }
}

/* Keep the contiguous tree order with a separate physical page table.
 * Require B > 0, an initialized live prefix and the same number and
 * grouping of heads as in the contiguous attention calculation. */
static inline void asif_mha_pow2_paged_gqa(const float *restrict q,
                                           const AsIfPagedKVPool *P,
                                           const AsIfPagedSeq *S,
                                           size_t layer,
                                           float *restrict out,
                                           size_t n_heads,
                                           size_t n_heads_kv,
                                           size_t cur_len) {
    const float inv_sqrt_d = 0.125f;
    const float log2e = asif_u32_to_f32(0x3fb8aa3bu);
    const size_t B = P->block_size;
    const size_t t_tiles = (cur_len + 15u) & ~(size_t)15u;
    const size_t group = n_heads / n_heads_kv;

    for (size_t h = 0; h < n_heads; h++) {
        size_t kvh = h / group;
        const float *qh = q + h * 64u;
        float *oh = out + h * 64u;

        int run_e = 0;
        float denom = 0.0f;
        float acc[64];
        memset(acc, 0, sizeof(acc));

        size_t logical = 0, offset = 0;
        for (size_t c = 0; c < t_tiles; c += 16u) {
            const float *k_ptrs[16];
            const float *v_ptrs[16];
            int tn[16];
            float tw[16];
            int ce = -1000000;

            if (B == 16u) {
                /* One lookup per full or partial tile. */
                int32_t phys = S->page_table[c >> 4];
                const float *kb = asif_paged_slot_ptr(P->K_blocks, P, phys, layer, kvh, 0u);
                const float *vb = asif_paged_slot_ptr(P->V_blocks, P, phys, layer, kvh, 0u);
                for (int k = 0; k < 16; k++) {
                    k_ptrs[k] = kb + (size_t)k * 64u;
                    v_ptrs[k] = vb + (size_t)k * 64u;
                }
            } else {
                /* At every run start, logical * B + offset = c + k and
                 * offset < B. Resolve the page once, then advance only
                 * within its live run. This removes lane-dependent div/rem
                 * and avoids the masked lookup in tests/llvm/page_lookup.c. */
                size_t live = cur_len - c < 16 ? cur_len - c : 16;
                size_t k = 0;
                while (k < live) {
                    size_t span = B - offset < live - k ? B - offset : live - k;
                    int32_t phys = S->page_table[logical];
                    const float *kb = asif_paged_slot_ptr(P->K_blocks, P, phys, layer, kvh, offset);
                    const float *vb = asif_paged_slot_ptr(P->V_blocks, P, phys, layer, kvh, offset);
                    for (size_t i = 0; i < span; ++i) {
                        k_ptrs[k+i] = kb + i * 64u;
                        v_ptrs[k+i] = vb + i * 64u;
                    }
                    k += span;
                    offset += span;
                    if (offset == B) {
                        offset = 0;
                        ++logical;
                    }
                }
                for (; k < 16; ++k) {
                    k_ptrs[k] = NULL;
                    v_ptrs[k] = NULL;
                }
            }

            for (int k = 0; k < 16; k++) {
                if (c + (size_t)k < cur_len) {
                    float sc = asif_dot_tree64(qh, k_ptrs[k]) * inv_sqrt_d;
                    float t = sc * log2e;
                    float nf = floorf(t + 0.5f);
                    tn[k] = (int)nf;
                    tw[k] = asif_exp2_poly_f32(t - nf);
                    if (tn[k] > ce) ce = tn[k];
                } else {
                    tn[k] = -1000000;
                    tw[k] = 0.0f;
                }
            }
            for (int k = 0; k < 16; k++) {
                if (c + (size_t)k < cur_len)
                    tw[k] = asif_scale_pow2_down(tw[k], ce - tn[k]);
            }
            float csum = asif_tree16_sum(tw);

            float tile_o[64];
#if defined(__x86_64__) && defined(__AVX512F__)
            for (int j = 0; j < 64; j += 16) {
                __m512 v[16];
                for (int k = 0; k < 16; k++) {
                    if (c + (size_t)k < cur_len)
                        v[k] = _mm512_mul_ps(_mm512_set1_ps(tw[k]), _mm512_loadu_ps(v_ptrs[k] + j));
                    else
                        v[k] = _mm512_setzero_ps();
                }
                __m512 a0 = _mm512_add_ps(v[0], v[8]),  a1 = _mm512_add_ps(v[1], v[9]);
                __m512 a2 = _mm512_add_ps(v[2], v[10]), a3 = _mm512_add_ps(v[3], v[11]);
                __m512 a4 = _mm512_add_ps(v[4], v[12]), a5 = _mm512_add_ps(v[5], v[13]);
                __m512 a6 = _mm512_add_ps(v[6], v[14]), a7 = _mm512_add_ps(v[7], v[15]);
                __m512 b0 = _mm512_add_ps(a0, a4), b1 = _mm512_add_ps(a1, a5);
                __m512 b2 = _mm512_add_ps(a2, a6), b3 = _mm512_add_ps(a3, a7);
                _mm512_storeu_ps(tile_o + j, _mm512_add_ps(_mm512_add_ps(b0, b2), _mm512_add_ps(b1, b3)));
            }
#else
            for (int j = 0; j < 64; j++) {
                float v[16];
                for (int k = 0; k < 16; k++)
                    v[k] = (c + (size_t)k < cur_len) ? (tw[k] * v_ptrs[k][j]) : 0.0f;
                tile_o[j] = asif_tree16_sum(v);
            }
#endif

            if (c == 0) {
                run_e = ce;
                denom = csum;
                memcpy(acc, tile_o, sizeof(acc));
            } else if (ce > run_e) {
                int sh = ce - run_e;
                denom = asif_scale_pow2_down(denom, sh) + csum;
                for (int j = 0; j < 64; j++)
                    acc[j] = asif_scale_pow2_down(acc[j], sh) + tile_o[j];
                run_e = ce;
            } else {
                int sh = run_e - ce;
                denom = denom + asif_scale_pow2_down(csum, sh);
                for (int j = 0; j < 64; j++)
                    acc[j] = acc[j] + asif_scale_pow2_down(tile_o[j], sh);
            }
        }
        float inv_den = 1.0f / denom;
        for (int j = 0; j < 64; j++) oh[j] = acc[j] * inv_den;
    }
}

#endif
