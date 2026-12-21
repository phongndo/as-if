#define _POSIX_C_SOURCE 200809L
/* Exercise the prefill schedule without a GGUF. Score every reference
 * token so that even a build with pruning runs every reference layer. */
#include "../../kernels/x86_64/llm_paged_attn.h"
#include "../../kernels/x86_64/llm_quantgemm.h"
#include <stdatomic.h>
#include <stdio.h>

#define CHECK(x) do { if (!(x)) { \
    fprintf(stderr, "prune.c:%d failed %s\n", __LINE__, #x); exit(1); \
} } while (0)

#if ASIF_SMOL_PRUNE_LAST != 1
#error "Build this test with ASIF_SMOL_PRUNE_LAST=1"
#endif

enum { D = 128, KV = 64, FF = 192, LAYERS = 2, VOCAB = 65,
       N = 19, STRIDE = N + 4, WORDS = LAYERS * STRIDE * KV };

/* Count actual work across all panel owners, including partial panels. */
static atomic_size_t blocks, queries, keys, attention;
static void project(const AsIfQ4Block *w, const AsIfQ4Packed *p, const AsIfQ8Block *x,
                    float *y, size_t m, size_t nb, size_t b, size_t lo, size_t hi) {
    blocks += (hi - lo) * nb * b;
    asif_q4_packed_gemm_range(w, p, x, y, m, nb, b, lo, hi);
}
static void rotate(float *v, size_t heads, const float *co, const float *si) {
    if (heads == D / 64) ++queries;
    else ++keys;
    asif_rope_apply_table(v, heads, co, si);
}

#define asif_q4_packed_gemm_range project
#define asif_rope_apply_table rotate
#define asif_mha_pow2_causal_gqa(...) (++attention, asif_mha_pow2_causal_gqa(__VA_ARGS__))
#define asif_mha_pow2_paged_gqa(...) (++attention, asif_mha_pow2_paged_gqa(__VA_ARGS__))
#if defined(__x86_64__) && !defined(__AVX512F__)
/* The external x86 RMSNorm loops require AVX-512. */
#define as_if_rmsnorm32_row as_if_rmsnorm32_scalar_row
#endif
#include "pages.h"

static void check_work(size_t scored) {
    size_t q = (LAYERS - 1) * N + scored;
    size_t kv = LAYERS * N;
    CHECK(queries == q && attention == q && keys == kv);
    CHECK(blocks == (kv * 2 * KV + q * (2 * D + 3 * FF) + scored * VOCAB) * (D / 32));
    queries = keys = attention = blocks = 0;
}

static AsIfQ4Block *matrix(size_t m, size_t n, AsIfQ4Packed *p) {
    static uint32_t seed = 1;
    AsIfQ4Block *w = malloc(m * (n / 32) * sizeof(*w));
    CHECK(w);
    for (size_t i = 0; i < m * (n / 32); ++i) {
        w[i].scale = (1 + i % 7) * 0x1p-8f;
        for (int j = 0; j < 16; ++j) {
            seed = 1664525u * seed + 1013904223u;
            w[i].qs[j] = seed >> 24;
        }
    }
    CHECK(!asif_q4_pack(w, m, n / 32, p));
    return w;
}

static float *norm(void) {
    float *w = page_record(D);
    for (int i = 0; i < D; ++i) w[i] = 1 + (i % 9) * 0x1p-5f;
    return w;
}

int main(void) {
    AsIfSmolModel m = {
        .n_layers = LAYERS, .D = D, .D_ff = FF, .vocab = VOCAB,
        .n_heads = D / 64, .n_heads_kv = KV / 64, .d_head = 64,
        .eps = 1e-5f, .rope_neg_step_bits = 0xbf04e08bu, .output_norm = norm(),
        .layers = calloc(LAYERS, sizeof(AsIfSmolLayer)),
    };
    CHECK(m.layers);
    m.token_embd = m.output_weight = matrix(VOCAB, D, &m.P_output);
    for (int i = 0; i < LAYERS; ++i) {
        AsIfSmolLayer *l = m.layers + i;
        l->attn_norm = norm();
        l->ffn_norm = norm();
        l->W_q = matrix(D, D, &l->P_q);
        l->W_k = matrix(KV, D, &l->P_k);
        l->W_v = matrix(KV, D, &l->P_v);
        l->W_o = matrix(D, D, &l->P_o);
        l->W_gate = matrix(FF, D, &l->P_gate);
        l->W_up = matrix(FF, D, &l->P_up);
        l->W_down = matrix(D, FF, &l->P_down);
    }

    uint32_t tok[N], next = 0;
    float *ref = page_record(2 * WORDS), *kv = page_record(2 * WORDS);
    float scores[VOCAB], result[VOCAB];
    for (int i = 0; i < N; ++i) {
        tok[i] = (5 + 17 * i) % VOCAB;
        memset(scores, 0xff, sizeof scores);
        next = asif_smol_forward_token(&m, i, tok[i], STRIDE, ref, ref + WORDS, scores, NULL);
        CHECK(page_greedy(scores, VOCAB, next));
    }
    check_work(N);
    for (size_t i = 0; i < 2 * WORDS; ++i)
        if (i / 64 % STRIDE >= N) CHECK(asif_f32_to_u32(ref[i]) == UINT32_MAX);
    AsIfPool *pool = asif_pool_create(3);
    CHECK(pool);
    /* First run single-token prefill, then split the batch at every
     * boundary. Compare untouched stride padding as well as live KV. */
    for (int split = -1; split < N; ++split) {
        memset(kv, 0xff, 2 * WORDS * sizeof(float));
        memset(result, 0xff, sizeof result);
        uint32_t id;
        if (split < 0) {
            for (int i = 0; i < N; ++i) {
                id = asif_smol_forward_token(&m, i, tok[i], STRIDE, kv, kv + WORDS,
                                             i + 1 == N ? result : NULL, pool);
                CHECK(i + 1 == N || !id);
            }
        } else {
            if (split) CHECK(!asif_smol_prefill_batch(&m, 0, tok, split, STRIDE,
                                                      kv, kv + WORDS, NULL, pool));
            id = asif_smol_prefill_batch(&m, split, tok + split, N - split, STRIDE,
                                         kv, kv + WORDS, result, pool);
        }
        check_work(1);
        CHECK(id == next && page_equal(scores, result, VOCAB));
        CHECK(!memcmp(kv, ref, 2 * WORDS * sizeof(float)));
    }

    AsIfPagedKVPool pages;
    AsIfPagedSeq seq;
    CHECK(!asif_paged_pool_init(&pages, LAYERS, KV / 64, 16, 2, 1));
    asif_paged_seq_init(&seq);
    memset(result, 0xff, sizeof result);
    for (int i = 0; i < N; ++i) {
        CHECK(!asif_smol_append_paged(&m, i, tok[i], &pages, &seq, i + 1 == N ? result : NULL, pool));
        CHECK(page_cache(&pages, &seq, ref, ref + WORDS, STRIDE, i + 1));
    }
    check_work(1);
    CHECK(page_equal(scores, result, VOCAB));
    asif_paged_seq_release(&pages, &seq);
    asif_paged_pool_free(&pages);
    CHECK(!asif_pool_destroy(pool));
    free(kv);
    free(ref);
    asif_smol_free(&m);
    printf("Pruned SmolLM prefill matched all %d splits, single-token and paged steps, layout %d.\n",
           N, ASIF_Q4_LAYOUT);
    return 0;
}
