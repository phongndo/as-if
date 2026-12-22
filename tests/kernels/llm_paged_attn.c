#define _POSIX_C_SOURCE 200809L
/* Functional checks for paged attention, page sharing and complete
 * greedy decision traces. The actual model run needs the Q4_0 file. */
#include "../inference/pages.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#pragma STDC FP_CONTRACT OFF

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

/* Uses unified `asif_smol_forward_token_paged` from `kernels/x86_64/llm_smol.h`. */

/* A full page pool must not turn a failed append into the token with
 * ID zero. No weights are needed because each error precedes embedding. */
static int rejected_appends(void) {
    AsIfSmolModel m = {.n_layers=1, .n_heads=1, .n_heads_kv=1, .d_head=64,
                       .D=64, .D_ff=64, .vocab=2};
    AsIfPagedKVPool p;
    AsIfPagedSeq src, dst;
    if (!asif_paged_pool_init(&p,1,1,0,1,0) ||
        !asif_paged_pool_init(&p,1,1,SIZE_MAX,1,0) ||
        asif_paged_pool_init(&p,1,1,2,1,0)) return 1;
    asif_paged_seq_init(&src);
    if (!asif_paged_ensure_writable_block(&p,&src,1) ||
        asif_paged_ensure_writable_block(&p,&src,0)) return 1;
    float key[64] = {1}, value[64] = {2}, stale[2] = {1,0};
    asif_paged_write_kv_layer(&p,&src,0,0,key,value);
    src.cur_len = 1;
    if (!asif_paged_fork_prefix(&p,&src,&src,1) ||
        !asif_paged_fork_prefix(&p,&dst,&src,2) ||
        asif_paged_fork_prefix(&p,&dst,&src,1)) return 1;
    if (asif_smol_append_paged(&m,1,0,&p,&dst,stale,NULL) != -1 ||
        asif_smol_append_paged(&m,1,0,&p,&dst,NULL,NULL) != -1 ||
        dst.cur_len != 1 || src.cur_len != 1 || dst.page_table[0] != 0 ||
        p.allocated_blocks != 1 || p.refcount[0] != 2 ||
        stale[0] != 1 || stale[1] != 0) return 1;
    /* A one-bit change in either plane or the first score must fail.
     * Garbage in the uncommitted second slot is immaterial. */
    p.K_blocks[64] = NAN;
    if (!page_cache(&p,&dst,key,value,1,1)) return 1;
    p.K_blocks[63] = -0.0f;
    if (page_cache(&p,&dst,key,value,1,1)) return 1;
    p.K_blocks[63] = 0;
    p.V_blocks[0] = 0x1.000002p+1f;
    if (page_cache(&p,&dst,key,value,1,1)) return 1;
    p.V_blocks[0] = value[0];
    float ref[] = {1,0,1,0}, observed[] = {0x1.000002p0f,0,1,0};
    if (page_equal(ref,observed,4) || !page_equal(ref,ref,4) ||
        page_greedy(ref,4,2) || page_greedy(ref,4,1)) return 1;
    ref[0] = observed[0] = NAN;
    if (page_equal(ref,observed,4)) return 1;
    asif_paged_seq_release(&p,&src);
    if (asif_smol_append_paged(&m,0,0,&p,&dst,stale,NULL) != -1 ||
        asif_smol_append_paged(&m,2,0,&p,&dst,stale,NULL) != -1 ||
        asif_smol_append_paged(&m,1,2,&p,&dst,stale,NULL) != -1 ||
        dst.cur_len != 1 || p.refcount[0] != 1 ||
        memcmp(p.K_blocks,key,sizeof key) || memcmp(p.V_blocks,value,sizeof value)) return 1;
    asif_paged_seq_release(&p,&dst);
    if (p.allocated_blocks) return 1;
    asif_paged_pool_free(&p);
    return 0;
}

/* Fork in the middle of a page. The first write on either side must copy the
 * shared page, keep its earlier rows and leave the other side alone. The forks
 * in main end on a page boundary, where nothing is copied. */
static int partial_page(void) {
    enum { NKV = 3, B = 4, LEN = 6, TOT = LEN + 1, ROW = NKV * 64 };
    AsIfPagedKVPool p;
    AsIfPagedSeq seq[2];
    static float k[2][NKV * TOT * 64], v[2][NKV * TOT * 64];
    if (asif_paged_pool_init(&p, 1, NKV, B, 8, 0)) return 1;
    asif_paged_seq_init(&seq[0]);
    for (size_t pos = 0; pos <= LEN; ++pos) {
        /* Both sides share the prefix, then append their own row. */
        if (pos == LEN && asif_paged_fork_prefix(&p, &seq[1], &seq[0], LEN)) return 1;
        for (size_t s = 0; s < 2; ++s) {
            float kr[ROW], vr[ROW];
            uint32_t own = pos == LEN ? (uint32_t)s : 0;
            gen_vec(kr, ROW, 0x4444u + (uint32_t)pos * 64u + own);
            gen_vec(vr, ROW, 0x5555u + (uint32_t)pos * 64u + own);
            for (size_t h = 0; h < NKV; ++h) {
                memcpy(k[s] + (h * TOT + pos) * 64, kr + h * 64, 64 * sizeof(float));
                memcpy(v[s] + (h * TOT + pos) * 64, vr + h * 64, 64 * sizeof(float));
            }
            if (pos < LEN && s) continue;
            if (asif_paged_ensure_writable_block(&p, &seq[s], pos / B)) return 1;
            asif_paged_write_kv_layer(&p, &seq[s], 0, pos, kr, vr);
            seq[s].cur_len = pos + 1;
        }
    }
    /* Page 0 is shared and the partial page is not. */
    if (p.allocated_blocks != 3 || seq[0].page_table[0] != seq[1].page_table[0] ||
        seq[0].page_table[1] == seq[1].page_table[1] ||
        p.refcount[seq[0].page_table[0]] != 2 || p.refcount[seq[0].page_table[1]] != 1 ||
        p.refcount[seq[1].page_table[1]] != 1 ||
        !memcmp(k[0], k[1], sizeof k[0]) || !memcmp(v[0], v[1], sizeof v[0])) return 1;
    for (size_t s = 0; s < 2; ++s)
        if (!page_cache(&p, &seq[s], k[s], v[s], TOT, TOT)) return 1;
    for (size_t s = 0; s < 2; ++s) asif_paged_seq_release(&p, &seq[s]);
    if (p.allocated_blocks) return 1;
    asif_paged_pool_free(&p);
    return 0;
}

int main(int argc, char **argv) {
    if (rejected_appends()) { fputs("failed append affected state or status\n", stderr); return 1; }
    if (partial_page()) { fputs("a fork inside a page changed a cache\n", stderr); return 1; }
    /* 1. A split-KV order that changes the result */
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

    /* 3. Synthetic Concurrent CoW Prefix-Caching (R=8, P=4 blocks=64 tok, D=24 tok across two blocks) */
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
        printf("CoW Prefix-Cache (R=%d, P=%zu blks, B=%d): %zu vs %zu phys blks (%.1f%% fewer live pages) "
               "0/%d diffs  hash=%016llx  PASS\n",
               R, pfx_blocks, B, total_blocks_shared, blocks_unshared,
               100.0 * (1.0 - (double)total_blocks_shared / (double)blocks_unshared),
               R * NH * 64, (unsigned long long)batch_hash);

        for (int r = 0; r < R; ++r) {
            if (!page_cache(&pool,&reqs[r],K_full[r],V_full[r],TOT,TOT)) return 1;
            asif_paged_seq_release(&pool,&reqs[r]);
        }
        asif_paged_seq_release(&pool,&pfx_seq);
        if (pool.allocated_blocks) return 1;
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
        if (!tpool) {
            fputs("Failed to start all eight pool participants\n", stderr);
            return 1;
        }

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

        /* Each request has eight chosen tokens and a ninth score row
         * after appending the last token. All 53 positions are live. */
        const size_t nv = M.vocab;
        const size_t decisions = R * GEN_LEN;
        const size_t scores = R * (GEN_LEN+1) * nv;
        const size_t kv = (size_t)M.n_layers * M.n_heads_kv * TOT_LEN * 64;
        float *k = page_record(R*kv), *v = page_record(R*kv);
        float *ref = page_record(scores), *paged = page_record(scores);
        uint32_t gen[R][GEN_LEN], id[R];

        for (int r = 0; r < R; ++r) {
            float *kr = k + r*kv, *vr = v + r*kv;
            float *row = ref + r*(GEN_LEN+1)*nv;
            for (uint32_t p = 0; p < P_LEN; ++p)
                asif_smol_forward_token(&M, p, prefix_toks[p], TOT_LEN, kr, vr, NULL, tpool);
            uint32_t next = 0;
            for (uint32_t s = 0; s < SUFFIX_LEN; ++s)
                next = asif_smol_forward_token(&M, P_LEN+s, suffixes[r][s], TOT_LEN,
                    kr, vr, s+1 == SUFFIX_LEN ? row : NULL, tpool);
            for (uint32_t g = 0; g < GEN_LEN; ++g) {
                if (!page_greedy(row+g*nv, nv, next)) return 1;
                gen[r][g] = next;
                next = asif_smol_forward_token(&M, P_LEN+SUFFIX_LEN+g, next, TOT_LEN,
                                               kr, vr, row+(g+1)*nv, tpool);
            }
        }

        AsIfPagedKVPool pool;
        AsIfPagedSeq prefix, seq[R];
        if (asif_paged_pool_init(&pool, M.n_layers, M.n_heads_kv, B, 96, 1)) return 1;
        asif_paged_seq_init(&prefix);
        for (uint32_t p = 0; p < P_LEN; ++p)
            if (asif_smol_append_paged(&M, p, prefix_toks[p], &pool, &prefix, NULL, tpool)) return 1;
        for (int r = 0; r < R; ++r)
            if (asif_paged_fork_prefix(&pool, &seq[r], &prefix, P_LEN)) return 1;
        asif_paged_seq_release(&pool, &prefix);

        /* Alternate direction after each suffix and decode column. */
        for (uint32_t s = 0; s < SUFFIX_LEN; ++s) {
            for (int t = 0; t < R; ++t) {
                int r = (s & 1) ? R-1-t : t;
                float *row = paged + r*(GEN_LEN+1)*nv;
                if (asif_smol_append_paged(&M, P_LEN+s, suffixes[r][s], &pool, &seq[r],
                                            s+1 == SUFFIX_LEN ? row : NULL, tpool)) return 1;
                if (s+1 == SUFFIX_LEN) id[r] = asif_greedy_argmax(row, nv);
            }
        }
        for (uint32_t g = 0; g < GEN_LEN; ++g) {
            for (int t = 0; t < R; ++t) {
                int r = (g & 1) ? R-1-t : t;
                float *row = paged + (r*(GEN_LEN+1)+g)*nv;
                if (id[r] != gen[r][g] || !page_greedy(row, nv, id[r])) return 1;
                if (asif_smol_append_paged(&M, P_LEN+SUFFIX_LEN+g, id[r], &pool, &seq[r],
                                            row+nv, tpool)) return 1;
                if (g+1 < GEN_LEN) id[r] = asif_greedy_argmax(row+nv, nv);
            }
        }
        if (!page_equal(ref, paged, scores)) {
            fputs("score mismatch in greedy serving\n", stderr);
            return 1;
        }
        for (int r = 0; r < R; ++r)
            if (!page_cache(&pool, &seq[r], k+r*kv, v+r*kv, TOT_LEN, TOT_LEN)) {
                fprintf(stderr, "live cache mismatch in greedy request %d\n", r);
                return 1;
            }

        const size_t unshared = R * ((TOT_LEN+B-1) / B);
        if (pool.allocated_blocks != unshared - (R-1)*(P_LEN/B)) return 1;
        printf("SmolLM2 greedy matched %zu IDs, %zu scores, %zu live K and V words each\n",
               decisions, scores, R*kv);
        printf("  score checksum %016llx  live pages %zu vs %zu unshared  capacity %zu\n",
               (unsigned long long)fnv1a_f32(paged, scores), pool.allocated_blocks,
               unshared, pool.max_blocks);
        for (int r = 0; r < R; ++r) asif_paged_seq_release(&pool, &seq[r]);
        if (pool.allocated_blocks) return 1;
        asif_paged_pool_free(&pool);
        free(k); free(v); free(ref); free(paged);
        if (asif_pool_destroy(tpool)) return 1;
        asif_smol_free(&M);
    } else {
        printf("SmolLM2-135M GGUF not found at %s (skipping 30L real-model check)\n", gguf_path);
    }

    return 0;
}
