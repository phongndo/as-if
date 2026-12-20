#define _POSIX_C_SOURCE 200809L
/* Cross-silicon verification & benchmark for formally verified PagedAttention &
 * Copy-on-Write Prefix-Cached KV-Block Sharing (AsIf/Optimizations/PagedAttention.lean).
 *
 * Tests:
 *   1. Arbitrary page sizes B in {4, 8, 16, 32} with scrambled/non-monotonic physical
 *      page tables vs contiguous causal attention (0 bit diffs across all cur_len).
 *   2. Concurrent prefix-cached serving (R=8 requests sharing P=4 prefix blocks = 64 tok)
 *      with CoW divergent decode & reversed batch order (0 bit diffs + exact KV savings).
 *   3. Real 30-layer SmolLM2-135M (Q4_0) shared-prefix multi-request serving (8 requests
 *      sharing a 41-token prompt prefix, divergent 8-token continuations + 8-token decode):
 *      verifies 0 / 393,216 logit bit diffs vs unshared contiguous serving + measures
 *      real physical KV block savings and prefix-cache TTFT speedup!
 */
#include "../../kernels/x86_64/llm_paged_attn.h"
#include "../../kernels/x86_64/llm_smol.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint32_t f32_bits(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }

static uint64_t fnv1a_f32(const float *a, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) {
        uint32_t u = f32_bits(a[i]);
        h ^= (uint64_t)u;
        h *= 1099511628211ULL;
    }
    return h;
}

static void gen_vec(float *dst, size_t n, uint32_t seed) {
    for (size_t i = 0; i < n; i++) {
        uint32_t s = (uint32_t)((i * 2654435761u) ^ seed);
        s ^= s >> 13; s *= 1274126177u; s ^= s >> 16;
        dst[i] = ((float)(s & 0xffffu) / 32768.0f - 1.0f) * 2.0f;
    }
}

/* Single-token 30-layer SmolLM2 forward using PagedAttention KV pool! */
static uint32_t asif_smol_forward_token_paged(const AsIfSmolModel *M,
                                              uint32_t pos,
                                              uint32_t tok,
                                              AsIfPagedKVPool *kv_pool,
                                              AsIfPagedSeq *seq,
                                              float *logits_out,
                                              AsIfPool *tpool) {
    const size_t D = M->D, D_ff = M->D_ff;
    const size_t nb_d = D / 32u, nb_ff = D_ff / 32u;
    const size_t kv_dim = M->n_heads_kv * M->d_head;

    if (asif_paged_ensure_writable_block(kv_pool, seq, (size_t)pos / kv_pool->block_size) != 0) {
        fprintf(stderr, "FATAL: paged KV pool OOM at pos=%u!\n", pos);
        exit(1);
    }

    float h[1024], x1[1024], q[1024], k[512], v[512], attn[1024], o[1024], h_mid[1024];
    float gate[2048], up[2048], ffn[2048], down[1024];
    AsIfQ8Block qd[32], qff[64];

    asif_smol_embed_token(M, tok, h);

    for (uint32_t l = 0; l < M->n_layers; l++) {
        const AsIfSmolLayer *L = &M->layers[l];

        as_if_rmsnorm32_row(x1, h, L->attn_norm, D, M->eps);
        asif_e8m0_quantize_q8(x1, qd, nb_d);
        {
            const AsIfQ4Block *w3[3]  = { L->W_q, L->W_k, L->W_v };
            const AsIfQ4Packed *p3[3] = { &L->P_q, &L->P_k, &L->P_v };
            float *y3[3]              = { q, k, v };
            size_t m3[3]              = { D, kv_dim, kv_dim };
            asif_q4_q8_gemm_multi(tpool, 3, w3, p3, y3, m3, qd, nb_d, 1);
        }

        asif_rope_apply_base(q, M->n_heads,    pos, M->rope_neg_step_bits);
        asif_rope_apply_base(k, M->n_heads_kv, pos, M->rope_neg_step_bits);
        asif_paged_write_kv_layer(kv_pool, seq, (size_t)l, (size_t)pos, k, v);

        asif_mha_pow2_paged_gqa(q, kv_pool, seq, (size_t)l, attn,
                                M->n_heads, M->n_heads_kv, (size_t)pos + 1u);
        asif_e8m0_quantize_q8(attn, qd, nb_d);
        asif_q4_q8_gemm_pool(tpool, L->W_o, &L->P_o, qd, o, D, nb_d, 1);
        asif_vec_add_f32(h, o, h_mid, D);

        as_if_rmsnorm32_row(x1, h_mid, L->ffn_norm, D, M->eps);
        asif_e8m0_quantize_q8(x1, qd, nb_d);
        {
            const AsIfQ4Block *w2[2]  = { L->W_gate, L->W_up };
            const AsIfQ4Packed *p2[2] = { &L->P_gate, &L->P_up };
            float *y2[2]              = { gate, up };
            size_t m2[2]              = { D_ff, D_ff };
            asif_q4_q8_gemm_multi(tpool, 2, w2, p2, y2, m2, qd, nb_d, 1);
        }
        asif_swiglu_f32(gate, up, ffn, D_ff);
        asif_e8m0_quantize_q8(ffn, qff, nb_ff);
        asif_q4_q8_gemm_pool(tpool, L->W_down, &L->P_down, qff, down, D, nb_ff, 1);
        asif_vec_add_f32(h_mid, down, h, D);
    }

    if ((size_t)pos + 1u > seq->cur_len) seq->cur_len = (size_t)pos + 1u;
    if (!logits_out) return 0u;
    as_if_rmsnorm32_row(x1, h, M->output_norm, D, M->eps);
    asif_e8m0_quantize_q8(x1, qd, nb_d);
    asif_q4_q8_gemm_pool(tpool, M->output_weight, &M->P_output, qd, logits_out, M->vocab, nb_d, 1);
    return asif_greedy_argmax(logits_out, M->vocab);
}

int main(int argc, char **argv) {
    /* 1. Hardware witness of Split-KV / FlashDecoding non-canonical order drift */
    {
        volatile float p0 = 16777216.0f, p1 = 1.0f, p2 = 1.0f;
        float canon = (p0 + p1) + p2;
        float split = p0 + (p1 + p2);
        if (f32_bits(canon) != 0x4b800000u || f32_bits(split) != 0x4b800001u) {
            fprintf(stderr, "FATAL: Split-KV counterexample mismatch!\n");
            return 1;
        }
        printf("Witness: Split-KV non-canonical merge 0x%08x vs canonical 0x%08x  PASS\n",
               f32_bits(split), f32_bits(canon));
    }

    /* 2. Synthetic PagedAttention equivalence across B in {4, 8, 16, 32} + scrambled pool */
    {
        enum { NH = 9, NKV = 3, MAX_T = 128 };
        float *Q = (float *)malloc(NH * 64 * sizeof(float));
        float *K = (float *)malloc(NKV * MAX_T * 64 * sizeof(float));
        float *V = (float *)malloc(NKV * MAX_T * 64 * sizeof(float));
        float *O_ref = (float *)malloc(NH * 64 * sizeof(float));
        float *O_pg  = (float *)malloc(NH * 64 * sizeof(float));
        gen_vec(Q, NH * 64, 0x1111u);
        gen_vec(K, NKV * MAX_T * 64, 0x2222u);
        gen_vec(V, NKV * MAX_T * 64, 0x3333u);

        const size_t block_sizes[4] = { 4, 8, 16, 32 };
        const size_t lens[7] = { 1, 7, 16, 17, 41, 65, 113 };
        uint64_t agg_hash = 14695981039346656037ULL;

        for (int bi = 0; bi < 4; bi++) {
            size_t B = block_sizes[bi];
            AsIfPagedKVPool pool;
            if (asif_paged_pool_init(&pool, 1, NKV, B, 64, /*scramble=*/1) != 0) return 1;
            AsIfPagedSeq seq;
            asif_paged_seq_init(&seq);
            for (size_t pos = 0; pos < MAX_T; pos++) {
                if (asif_paged_ensure_writable_block(&pool, &seq, pos / B) != 0) return 1;
                float kr[NKV * 64], vr[NKV * 64];
                for (size_t kh = 0; kh < NKV; kh++) {
                    memcpy(kr + kh * 64, K + (kh * MAX_T + pos) * 64, 64 * sizeof(float));
                    memcpy(vr + kh * 64, V + (kh * MAX_T + pos) * 64, 64 * sizeof(float));
                }
                asif_paged_write_kv_layer(&pool, &seq, 0, pos, kr, vr);
                seq.cur_len = pos + 1;
            }
            for (int li = 0; li < 7; li++) {
                size_t cur_len = lens[li];
                asif_mha_pow2_causal_gqa(Q, K, V, O_ref, NH, NKV, MAX_T, cur_len);
                asif_mha_pow2_paged_gqa(Q, &pool, &seq, 0, O_pg, NH, NKV, cur_len);
                if (memcmp(O_ref, O_pg, NH * 64 * sizeof(float)) != 0) {
                    fprintf(stderr, "FATAL: PagedAttention mismatch at B=%zu cur_len=%zu!\n", B, cur_len);
                    return 1;
                }
                agg_hash ^= fnv1a_f32(O_pg, NH * 64);
                agg_hash *= 1099511628211ULL;
            }
            asif_paged_pool_free(&pool);
        }
        printf("Synthetic PagedAttention (B={4,8,16,32}, 7 lengths, scrambled pool): "
               "0/16128 diffs  hash=%016llx  PASS\n", (unsigned long long)agg_hash);
        free(Q); free(K); free(V); free(O_ref); free(O_pg);
    }

    /* 3. Synthetic Concurrent CoW Prefix-Caching (R=8, P=4 blocks=64 tok, D=2 blocks=32 tok) */
    {
        enum { R = 8, NH = 9, NKV = 3, B = 16, P_TOK = 64, D_TOK = 24, TOT = P_TOK + D_TOK };
        AsIfPagedKVPool pool;
        if (asif_paged_pool_init(&pool, 1, NKV, B, 64, /*scramble=*/1) != 0) return 1;

        float *K_pfx = (float *)malloc(NKV * P_TOK * 64 * sizeof(float));
        float *V_pfx = (float *)malloc(NKV * P_TOK * 64 * sizeof(float));
        gen_vec(K_pfx, NKV * P_TOK * 64, 0xaaaa0001u);
        gen_vec(V_pfx, NKV * P_TOK * 64, 0xbbbb0001u);

        /* Prefill shared prefix ONCE */
        AsIfPagedSeq pfx_seq;
        asif_paged_seq_init(&pfx_seq);
        for (size_t pos = 0; pos < P_TOK; pos++) {
            if (asif_paged_ensure_writable_block(&pool, &pfx_seq, pos / B) != 0) return 1;
            float kr[NKV * 64], vr[NKV * 64];
            for (size_t kh = 0; kh < NKV; kh++) {
                memcpy(kr + kh * 64, K_pfx + (kh * P_TOK + pos) * 64, 64 * sizeof(float));
                memcpy(vr + kh * 64, V_pfx + (kh * P_TOK + pos) * 64, 64 * sizeof(float));
            }
            asif_paged_write_kv_layer(&pool, &pfx_seq, 0, pos, kr, vr);
            pfx_seq.cur_len = pos + 1;
        }
        size_t pfx_blocks = pool.allocated_blocks;

        /* Fork R=8 concurrent requests & interleave divergent token appends */
        AsIfPagedSeq reqs[R];
        float *K_full[R], *V_full[R], *Q_req[R];
        for (int r = 0; r < R; r++) {
            if (asif_paged_fork_prefix(&pool, &reqs[r], &pfx_seq, P_TOK) != 0) return 1;
            K_full[r] = (float *)malloc(NKV * TOT * 64 * sizeof(float));
            V_full[r] = (float *)malloc(NKV * TOT * 64 * sizeof(float));
            Q_req[r]  = (float *)malloc(NH * 64 * sizeof(float));
            gen_vec(Q_req[r], NH * 64, 0xc000u + (uint32_t)r * 97u);
            for (size_t kh = 0; kh < NKV; kh++) {
                memcpy(K_full[r] + kh * TOT * 64, K_pfx + kh * P_TOK * 64, P_TOK * 64 * sizeof(float));
                memcpy(V_full[r] + kh * TOT * 64, V_pfx + kh * P_TOK * 64, P_TOK * 64 * sizeof(float));
            }
        }
        /* Interleaved decode writes across all 8 requests */
        for (size_t step = 0; step < D_TOK; step++) {
            size_t pos = P_TOK + step;
            for (int r = 0; r < R; r++) {
                int rr = (step & 1u) ? (R - 1 - r) : r;
                float kr[NKV * 64], vr[NKV * 64];
                gen_vec(kr, NKV * 64, 0xd0000u + (uint32_t)rr * 1009u + (uint32_t)step);
                gen_vec(vr, NKV * 64, 0xe0000u + (uint32_t)rr * 1009u + (uint32_t)step);
                if (asif_paged_ensure_writable_block(&pool, &reqs[rr], pos / B) != 0) return 1;
                asif_paged_write_kv_layer(&pool, &reqs[rr], 0, pos, kr, vr);
                reqs[rr].cur_len = pos + 1;
                for (size_t kh = 0; kh < NKV; kh++) {
                    memcpy(K_full[rr] + (kh * TOT + pos) * 64, kr + kh * 64, 64 * sizeof(float));
                    memcpy(V_full[rr] + (kh * TOT + pos) * 64, vr + kh * 64, 64 * sizeof(float));
                }
            }
        }
        size_t total_blocks_shared = pool.allocated_blocks;
        size_t blocks_unshared = R * ((TOT + B - 1u) / B);

        /* Evaluate in reversed batch order & compare against isolated contiguous reference */
        float O_ref[NH * 64], O_pg[NH * 64];
        uint64_t batch_hash = 14695981039346656037ULL;
        for (int r = R - 1; r >= 0; r--) {
            asif_mha_pow2_causal_gqa(Q_req[r], K_full[r], V_full[r], O_ref, NH, NKV, TOT, TOT);
            asif_mha_pow2_paged_gqa(Q_req[r], &pool, &reqs[r], 0, O_pg, NH, NKV, TOT);
            if (memcmp(O_ref, O_pg, sizeof(O_ref)) != 0) {
                fprintf(stderr, "FATAL: Prefix-cached CoW divergence at req %d!\n", r);
                return 1;
            }
            batch_hash ^= fnv1a_f32(O_pg, NH * 64);
            batch_hash *= 1099511628211ULL;
        }
        printf("CoW Prefix-Cache (R=%d, P=%zu blks, B=%d): %zu vs %zu phys blks (%.1f%% KV RAM saved) "
               "0/%d diffs  hash=%016llx  PASS\n",
               R, pfx_blocks, B, total_blocks_shared, blocks_unshared,
               100.0 * (1.0 - (double)total_blocks_shared / (double)blocks_unshared),
               R * NH * 64, (unsigned long long)batch_hash);

        for (int r = 0; r < R; r++) { free(K_full[r]); free(V_full[r]); free(Q_req[r]); }
        free(K_pfx); free(V_pfx);
        asif_paged_pool_free(&pool);
    }

    /* 4. Real 30-Layer SmolLM2-135M (Q4_0) Shared-Prefix Paged Serving (when GGUF present) */
    const char *gguf_path = (argc > 1) ? argv[1] : ".local/refs/smol-q4_0.gguf";
    FILE *probe = fopen(gguf_path, "rb");
    if (probe) {
        fclose(probe);
        AsIfSmolModel M;
        if (asif_smol_load_gguf(gguf_path, &M) != 0) {
            fprintf(stderr, "FATAL: failed to load %s\n", gguf_path);
            return 1;
        }
        AsIfPool *tpool = asif_pool_create(8);

        /* Real 41-token shared system/prompt prefix from SmolLM2 benchmark */
        const uint32_t prefix_toks[41] = {
            1, 281, 2124, 281, 1301, 4769, 284, 344, 6509, 282, 260, 1462, 282, 260,
            1956, 30, 198, 198, 1699, 253, 1899, 441, 260, 3260, 282, 260, 3051, 28,
            504, 260, 1081, 314, 253, 2180, 1353, 30, 198, 198, 378, 346, 314
        };
        enum { R = 8, P_LEN = 41, SUFFIX_LEN = 4, GEN_LEN = 8, TOT_LEN = P_LEN + SUFFIX_LEN + GEN_LEN, B = 8 };
        /* 8 distinct user continuation suffixes (4 tokens each) */
        const uint32_t suffixes[R][SUFFIX_LEN] = {
            { 253, 1301, 282, 260 },
            { 357, 2180, 314, 253 },
            { 260, 1462, 282, 253 },
            { 1081, 314, 260, 1956 },
            { 344, 6509, 284, 260 },
            { 4769, 281, 1301, 30 },
            { 2124, 314, 253, 3260 },
            { 3051, 28, 504, 260 }
        };

        /* A. Unshared contiguous baseline: prefill + suffix + decode all R=8 requests from scratch */
        size_t kv_floats = (size_t)M.n_layers * M.n_heads_kv * TOT_LEN * 64u;
        float *Kc = (float *)malloc(kv_floats * sizeof(float));
        float *Vc = (float *)malloc(kv_floats * sizeof(float));
        float *logits_ref = (float *)malloc((size_t)R * M.vocab * sizeof(float));
        uint32_t gen_ref[R][GEN_LEN];

        uint64_t t_unshared_0 = now_ns();
        for (int r = 0; r < R; r++) {
            for (uint32_t p = 0; p < P_LEN; p++)
                asif_smol_forward_token(&M, p, prefix_toks[p], TOT_LEN, Kc, Vc, NULL, tpool);
            uint32_t next_tok = 0;
            for (uint32_t s = 0; s < SUFFIX_LEN; s++) {
                float *lo = (s + 1u == SUFFIX_LEN) ? (logits_ref + (size_t)r * M.vocab) : NULL;
                next_tok = asif_smol_forward_token(&M, P_LEN + s, suffixes[r][s], TOT_LEN, Kc, Vc, lo, tpool);
            }
            for (uint32_t g = 0; g < GEN_LEN; g++) {
                gen_ref[r][g] = next_tok;
                float *lo = (g + 1u == GEN_LEN) ? (logits_ref + (size_t)r * M.vocab) : NULL;
                next_tok = asif_smol_forward_token(&M, P_LEN + SUFFIX_LEN + g, next_tok, TOT_LEN, Kc, Vc, lo, tpool);
            }
        }
        double ms_unshared = (double)(now_ns() - t_unshared_0) / 1e6;

        /* B. Paged + CoW Prefix-Cached serving (B=8, scrambled physical pages, interleaved R=8) */
        AsIfPagedKVPool kv_pool;
        if (asif_paged_pool_init(&kv_pool, M.n_layers, M.n_heads_kv, B, 96, /*scramble=*/1) != 0) return 1;
        AsIfPagedSeq pfx_seq, reqs[R];
        asif_paged_seq_init(&pfx_seq);
        float *logits_pg = (float *)malloc((size_t)R * M.vocab * sizeof(float));
        uint32_t gen_pg[R][GEN_LEN];
        uint32_t cur_tok[R];

        uint64_t t_paged_0 = now_ns();
        /* Prefill 41-token shared prefix ONCE */
        for (uint32_t p = 0; p < P_LEN; p++)
            asif_smol_forward_token_paged(&M, p, prefix_toks[p], &kv_pool, &pfx_seq, NULL, tpool);
        /* Fork R=8 concurrent requests via zero-copy CoW */
        for (int r = 0; r < R; r++) {
            if (asif_paged_fork_prefix(&kv_pool, &reqs[r], &pfx_seq, P_LEN) != 0) return 1;
        }
        asif_paged_seq_release(&kv_pool, &pfx_seq);

        /* Interleaved suffix prefill + 8-step autoregressive decode across R=8 (reversed parity!) */
        for (uint32_t s = 0; s < SUFFIX_LEN; s++) {
            for (int r = 0; r < R; r++) {
                int rr = (s & 1u) ? (R - 1 - r) : r;
                float *lo = (s + 1u == SUFFIX_LEN) ? (logits_pg + (size_t)rr * M.vocab) : NULL;
                cur_tok[rr] = asif_smol_forward_token_paged(
                    &M, P_LEN + s, suffixes[rr][s], &kv_pool, &reqs[rr], lo, tpool);
            }
        }
        for (uint32_t g = 0; g < GEN_LEN; g++) {
            for (int r = 0; r < R; r++) {
                int rr = (g & 1u) ? (R - 1 - r) : r;
                gen_pg[rr][g] = cur_tok[rr];
                float *lo = (g + 1u == GEN_LEN) ? (logits_pg + (size_t)rr * M.vocab) : NULL;
                cur_tok[rr] = asif_smol_forward_token_paged(
                    &M, P_LEN + SUFFIX_LEN + g, cur_tok[rr], &kv_pool, &reqs[rr], lo, tpool);
            }
        }
        double ms_paged = (double)(now_ns() - t_paged_0) / 1e6;

        /* Verify 0 bit diffs across ALL 8 requests' final 49,152-vocab logits & all 64 tokens */
        size_t total_logit_diffs = 0;
        size_t total_tok_diffs = 0;
        for (int r = 0; r < R; r++) {
            for (uint32_t g = 0; g < GEN_LEN; g++)
                if (gen_ref[r][g] != gen_pg[r][g]) total_tok_diffs++;
            const float *lr = logits_ref + (size_t)r * M.vocab;
            const float *lp = logits_pg  + (size_t)r * M.vocab;
            for (uint32_t v = 0; v < M.vocab; v++)
                if (f32_bits(lr[v]) != f32_bits(lp[v])) total_logit_diffs++;
        }
        size_t unshared_blocks = R * ((TOT_LEN + B - 1u) / B);
        size_t shared_blocks = kv_pool.allocated_blocks;
        uint64_t smol_hash = fnv1a_f32(logits_pg, (size_t)R * M.vocab);

        printf("SmolLM2-135M 30L Paged+PrefixCache (R=%d, P=%d, B=%d, scrambled pool):\n",
               R, P_LEN, B);
        printf("  logits: %zu/%zu bit diffs  tokens: %zu/%d diffs  hash=%016llx\n",
               total_logit_diffs, (size_t)R * M.vocab, total_tok_diffs, R * GEN_LEN,
               (unsigned long long)smol_hash);
        printf("  KV blocks: %zu vs %zu (%.1f%% KV RAM saved)  "
               "time: %.1f ms vs %.1f ms (%.2fx faster serving)\n",
               shared_blocks, unshared_blocks,
               100.0 * (1.0 - (double)shared_blocks / (double)unshared_blocks),
               ms_paged, ms_unshared, ms_unshared / ms_paged);

        if (total_logit_diffs != 0 || total_tok_diffs != 0) {
            fprintf(stderr, "FATAL: SmolLM2-135M PagedAttention diverged!\n");
            return 1;
        }
        for (int r = 0; r < R; r++) asif_paged_seq_release(&kv_pool, &reqs[r]);
        asif_paged_pool_free(&kv_pool);
        free(Kc); free(Vc); free(logits_ref); free(logits_pg);
        asif_pool_destroy(tpool);
        asif_smol_free(&M);
    } else {
        printf("SmolLM2-135M GGUF not found at %s (skipping 30L real-model check)\n", gguf_path);
    }

    return 0;
}
