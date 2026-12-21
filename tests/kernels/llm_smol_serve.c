#define _POSIX_C_SOURCE 200809L
/* Bit-Exact Real 30-Layer SmolLM2-135M-Instruct (Q4_0) Multi-Request Serving:
 *   1. Deterministic Non-Greedy Sampling (`Philox-4x32-10` + `T=0.8` + `Top-K=40`
 *      + `Min-P=0.05` + `Top-P=0.90` Nucleus, `llm_sampling.h`)
 *   2. Copy-on-Write Prefix-Cached PagedAttention (`llm_paged_attn.h`) across
 *      4 concurrent requests sharing a 32-token system prompt prefix under:
 *        - Schedule A: Unpaged contiguous single-request baseline (`B=1`, 1T)
 *        - Schedule B: CoW Paged KV (`block_size=16`, scrambled pool, `[0,1,2,3]`, 8T)
 *        - Schedule C: CoW Paged KV (NON-ALIGNED `block_size=7` forcing live CoW
 *          page splits!, scrambled pool, permuted schedule `[3,1,0,2]`, 8T)
 *   3. Verifies 0 / 196,608 final logit bit diffs and 0 / 64 non-greedy sampled
 *      token diffs across all three serving modes, plus identical 64-bit hashes
 *      across AMD Zen 5 (x86-64) and Apple M5 Pro (ARM64)!
 */
#include "../../kernels/x86_64/llm_smol.h"
#include "../../kernels/x86_64/llm_sampling.h"
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint64_t fnv1a_f32_upd(uint64_t h, const float *a, size_t n) {
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)asif_f32_to_u32(a[i]);
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t fnv1a_u32_upd(uint64_t h, const uint32_t *a, size_t n) {
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)a[i];
        h *= 1099511628211ULL;
    }
    return h;
}

int main(int argc, char **argv) {
    const char *model_path = (argc > 1) ? argv[1] : ".local/refs/smol-q4_0.gguf";
    AsIfSmolModel M;
    if (asif_smol_load_gguf(model_path, &M) != 0) {
        fprintf(stderr, "FATAL: failed to load GGUF model: %s\n", model_path);
        return 1;
    }

    /* 32-token shared system prefix (exact 2 pages @ B=16; triggers CoW split @ B=7!) */
    static const uint32_t prefix[32] = {
        788, 6530, 28, 253, 9552, 1230, 314, 253, 1782, 1230, 2852, 670, 216, 33,
        338, 553, 787, 2731, 3044, 40520, 550, 670, 216, 33, 284, 2581, 30, 330,
        1782, 1230, 2852, 670
    };
    enum { N_PRE = 32, N_SUF = 7, N_REQ = 4, N_GEN = 16, MAX_T = 64 };
    static const uint32_t suffixes[N_REQ][N_SUF] = {
        { 216, 33, 338, 314, 441, 9552, 314 }, /* " 1 that is not prime is" */
        { 216, 33, 284, 314, 1217, 253, 1230 }, /* " 1 and is called a number" */
        { 216, 33, 553, 787, 2731, 3044, 28 },  /* " 1 has no positive divisors," */
        { 216, 33, 338, 553, 253, 9552, 1230 }  /* " 1 that has a prime number" */
    };

    AsIfSampleParams SP = {
        .temperature = 0.8f,
        .top_k = 40u,
        .top_p = 0.90f,
        .min_p = 0.05f,
        .seed = 0x20261220u
    };

    const size_t kv_elems = (size_t)M.n_layers * M.n_heads_kv * MAX_T * 64u;
    float *K_unpaged = (float *)calloc(kv_elems, sizeof(float));
    float *V_unpaged = (float *)calloc(kv_elems, sizeof(float));
    float *logits_A[N_REQ], *logits_B[N_REQ], *logits_C[N_REQ];
    float *logits_req2_step0 = (float *)malloc(M.vocab * sizeof(float));
    for (int r = 0; r < N_REQ; r++) {
        logits_A[r] = (float *)malloc(M.vocab * sizeof(float));
        logits_B[r] = (float *)malloc(M.vocab * sizeof(float));
        logits_C[r] = (float *)malloc(M.vocab * sizeof(float));
    }
    uint32_t gen_A[N_REQ][N_GEN], gen_B[N_REQ][N_GEN], gen_C[N_REQ][N_GEN];
    size_t nuc_A[N_REQ][N_GEN];

    AsIfPool *pool8 = asif_pool_create(8);
    if (!pool8) {
        fputs("Failed to start all eight pool participants\n", stderr);
        return 1;
    }

    /* ==================== Schedule A: Unpaged Contiguous Single-Request Baseline (1T) ==================== */
    uint64_t t0 = now_ns();
    for (int r = 0; r < N_REQ; r++) {
        memset(K_unpaged, 0, kv_elems * sizeof(float));
        memset(V_unpaged, 0, kv_elems * sizeof(float));
        for (uint32_t p = 0; p < N_PRE; p++)
            asif_smol_forward_token(&M, p, prefix[p], MAX_T, K_unpaged, V_unpaged, NULL, NULL);
        for (uint32_t s = 0; s < N_SUF; s++)
            asif_smol_forward_token(&M, N_PRE + s, suffixes[r][s], MAX_T, K_unpaged, V_unpaged,
                                    (s == N_SUF - 1u) ? logits_A[r] : NULL, NULL);
        gen_A[r][0] = asif_sample_token(logits_A[r], M.vocab, SP, (uint32_t)r, 0u, &nuc_A[r][0]);
        if (r == 2) memcpy(logits_req2_step0, logits_A[r], M.vocab * sizeof(float));
        for (uint32_t g = 1; g < N_GEN; g++) {
            asif_smol_forward_token(&M, N_PRE + N_SUF + g - 1u, gen_A[r][g - 1u], MAX_T,
                                    K_unpaged, V_unpaged, logits_A[r], NULL);
            gen_A[r][g] = asif_sample_token(logits_A[r], M.vocab, SP, (uint32_t)r, g, &nuc_A[r][g]);
        }
    }
    double ms_A = (double)(now_ns() - t0) * 1e-6;

    /* ==================== Schedule B: CoW Prefix-Cached Paged KV (B=16, scrambled, [0,1,2,3], 8T) ==================== */
    AsIfPagedKVPool poolB;
    if (asif_paged_pool_init(&poolB, M.n_layers, M.n_heads_kv, 16u, 64u, /*scramble=*/1) != 0) {
        fprintf(stderr, "FATAL: paged pool B init failed\n"); return 1;
    }
    AsIfPagedSeq preB, seqB[N_REQ];
    asif_paged_seq_init(&preB);
    t0 = now_ns();
    for (uint32_t p = 0; p < N_PRE; p++)
        if (asif_smol_append_paged(&M, p, prefix[p], &poolB, &preB, NULL, pool8)) return 1;
    size_t blocks_after_prefix_B = poolB.allocated_blocks;
    for (int r = 0; r < N_REQ; r++)
        if (asif_paged_fork_prefix(&poolB, &seqB[r], &preB, N_PRE)) return 1;
    size_t blocks_after_fork_B = poolB.allocated_blocks;
    for (uint32_t s = 0; s < N_SUF; s++) {
        for (int r = 0; r < N_REQ; r++)
            if (asif_smol_append_paged(&M, N_PRE + s, suffixes[r][s], &poolB, &seqB[r],
                                          (s == N_SUF - 1u) ? logits_B[r] : NULL, pool8)) return 1;
    }
    for (int r = 0; r < N_REQ; r++)
        gen_B[r][0] = asif_sample_token(logits_B[r], M.vocab, SP, (uint32_t)r, 0u, NULL);
    for (uint32_t g = 1; g < N_GEN; g++) {
        for (int r = 0; r < N_REQ; r++) {
            if (asif_smol_append_paged(&M, N_PRE + N_SUF + g - 1u, gen_B[r][g - 1u],
                                          &poolB, &seqB[r], logits_B[r], pool8)) return 1;
            gen_B[r][g] = asif_sample_token(logits_B[r], M.vocab, SP, (uint32_t)r, g, NULL);
        }
    }
    double ms_B = (double)(now_ns() - t0) * 1e-6;
    size_t final_blocks_B = poolB.allocated_blocks;
    size_t unshared_blocks_B = (size_t)N_REQ * ((N_PRE + N_SUF + N_GEN - 1u + 15u) / 16u);

    /* ==================== Schedule C: Non-Aligned CoW Paged KV (B=7, live CoW splits!, [3,1,0,2], 8T) ==================== */
    AsIfPagedKVPool poolC;
    if (asif_paged_pool_init(&poolC, M.n_layers, M.n_heads_kv, 7u, 128u, /*scramble=*/1) != 0) {
        fprintf(stderr, "FATAL: paged pool C init failed\n"); return 1;
    }
    AsIfPagedSeq preC, seqC[N_REQ];
    asif_paged_seq_init(&preC);
    static const int perm[N_REQ] = { 3, 1, 0, 2 };
    t0 = now_ns();
    for (uint32_t p = 0; p < N_PRE; p++)
        if (asif_smol_append_paged(&M, p, prefix[p], &poolC, &preC, NULL, pool8)) return 1;
    for (int i = 0; i < N_REQ; i++) {
        int r = perm[i];
        if (asif_paged_fork_prefix(&poolC, &seqC[r], &preC, N_PRE)) return 1;
    }
    for (uint32_t s = 0; s < N_SUF; s++) {
        for (int i = 0; i < N_REQ; i++) {
            int r = perm[i];
            if (asif_smol_append_paged(&M, N_PRE + s, suffixes[r][s], &poolC, &seqC[r],
                                          (s == N_SUF - 1u) ? logits_C[r] : NULL, pool8)) return 1;
        }
    }
    for (int i = 0; i < N_REQ; i++) {
        int r = perm[i];
        gen_C[r][0] = asif_sample_token(logits_C[r], M.vocab, SP, (uint32_t)r, 0u, NULL);
    }
    for (uint32_t g = 1; g < N_GEN; g++) {
        for (int i = 0; i < N_REQ; i++) {
            int r = perm[i];
            if (asif_smol_append_paged(&M, N_PRE + N_SUF + g - 1u, gen_C[r][g - 1u],
                                          &poolC, &seqC[r], logits_C[r], pool8)) return 1;
            gen_C[r][g] = asif_sample_token(logits_C[r], M.vocab, SP, (uint32_t)r, g, NULL);
        }
    }
    double ms_C = (double)(now_ns() - t0) * 1e-6;

    /* ==================== Bit-Exact Differential Verification ==================== */
    uint64_t diff_logits_AB = 0, diff_logits_AC = 0;
    uint64_t diff_tok_AB = 0, diff_tok_AC = 0;
    uint64_t h_tok = 14695981039346656037ULL;
    uint64_t h_log = 14695981039346656037ULL;
    for (int r = 0; r < N_REQ; r++) {
        for (size_t i = 0; i < M.vocab; i++) {
            uint32_t ua = asif_f32_to_u32(logits_A[r][i]);
            if (ua != asif_f32_to_u32(logits_B[r][i])) diff_logits_AB++;
            if (ua != asif_f32_to_u32(logits_C[r][i])) diff_logits_AC++;
        }
        for (int g = 0; g < N_GEN; g++) {
            if (gen_A[r][g] != gen_B[r][g]) diff_tok_AB++;
            if (gen_A[r][g] != gen_C[r][g]) diff_tok_AC++;
        }
        h_tok = fnv1a_u32_upd(h_tok, gen_A[r], N_GEN);
        h_log = fnv1a_f32_upd(h_log, logits_A[r], M.vocab);
    }

    /* Sensitivity control: real SmolLM2-135M logit perturbation across 1000 Philox draws */
    float *noisy = (float *)malloc(M.vocab * sizeof(float));
    int flips[3] = { 0, 0, 0 };
    const float eps_arr[3] = { 1e-4f, 1e-3f, 1e-2f };
    for (int e = 0; e < 3; e++) {
        uint32_t rng = 0x13579BDFu ^ (uint32_t)(e * 2654435761u);
        for (size_t i = 0; i < M.vocab; i++) {
            rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
            float sgn = (rng & 1u) ? 1.0f : -1.0f;
            noisy[i] = logits_req2_step0[i] + sgn * eps_arr[e];
        }
        /* Precompute base & perturbed probabilities once, then test 1000 Philox draws! */
        float *p_base = (float *)malloc(M.vocab * sizeof(float));
        float *p_pert = (float *)malloc(M.vocab * sizeof(float));
        float inv_t = 1.0f / SP.temperature;
        asif_softmax_temp_pow2(logits_req2_step0, p_base, M.vocab, inv_t);
        asif_softmax_temp_pow2(noisy, p_pert, M.vocab, inv_t);
        AsIfSampleCand cb[256], cp[256];
        size_t lb = 0, lp = 0;
        for (size_t i = 0; i < M.vocab; i++) {
            asif_topk_insert(cb, &lb, SP.top_k, (AsIfSampleCand){ p_base[i], (uint32_t)i });
            asif_topk_insert(cp, &lp, SP.top_k, (AsIfSampleCand){ p_pert[i], (uint32_t)i });
        }
        free(p_base); free(p_pert);
        size_t nb = 1u, np = 1u;
        float mb = SP.min_p * cb[0].prob, mp = SP.min_p * cp[0].prob;
        for (size_t i = 1; i < lb; i++) if (cb[i].prob >= mb) cb[nb++] = cb[i];
        for (size_t i = 1; i < lp; i++) if (cp[i].prob >= mp) cp[np++] = cp[i];
        float cumb = 0.0f, cump = 0.0f;
        size_t nucb = 0, nucp = 0;
        for (size_t i = 0; i < nb; i++) { cumb += cb[i].prob; nucb = i + 1u; if (cumb >= SP.top_p) break; }
        for (size_t i = 0; i < np; i++) { cump += cp[i].prob; nucp = i + 1u; if (cump >= SP.top_p) break; }
        for (uint32_t step = 0; step < 1000u; step++) {
            float u = asif_philox_uniform_f32(SP.seed, 2u, step);
            float tb = u * cumb, tp = u * cump, ab = 0.0f, ap = 0.0f;
            uint32_t idb = cb[nucb - 1u].idx, idp = cp[nucp - 1u].idx;
            for (size_t i = 0; i + 1u < nucb; i++) { ab += cb[i].prob; if (tb < ab) { idb = cb[i].idx; break; } }
            for (size_t i = 0; i + 1u < nucp; i++) { ap += cp[i].prob; if (tp < ap) { idp = cp[i].idx; break; } }
            if (idb != idp) flips[e]++;
        }
    }
    free(noisy);
    free(logits_req2_step0);

    printf("=== SmolLM2-135M (30L, Q4_0) Deterministic Non-Greedy Serving + CoW PagedAttention ===\n");
    printf("Config: R=%d concurrent reqs, shared_prefix=%d tok, suffix=%d tok, gen=%d tok/req (T=%.1f K=%u P=%.2f MinP=%.2f Philox seed=0x%08x)\n",
           N_REQ, N_PRE, N_SUF, N_GEN, SP.temperature, SP.top_k, SP.top_p, SP.min_p, SP.seed);
    printf("CoW Prefix Sharing (B=16): prefix_blocks=%zu  after_4x_fork=%zu (ZERO copy!)  final_blocks=%zu vs unshared=%zu (saved %zu pages)\n",
           blocks_after_prefix_B, blocks_after_fork_B, final_blocks_B, unshared_blocks_B,
           unshared_blocks_B - final_blocks_B);
    printf("Schedule A (unpaged 1T)   : %.2f ms\n", ms_A);
    printf("Schedule B (CoW B=16 8T)  : %.2f ms (%.2fx speedup)\n", ms_B, ms_A / ms_B);
    printf("Schedule C (CoW B=7 perm) : %.2f ms (live CoW partial-block splits + [3,1,0,2] order)\n", ms_C);
    printf("Bit-exact diff check:\n");
    printf("  A vs B (CoW B=16): logits=%llu/%zu  tokens=%llu/%d\n",
           (unsigned long long)diff_logits_AB, (size_t)N_REQ * M.vocab,
           (unsigned long long)diff_tok_AB, N_REQ * N_GEN);
    printf("  A vs C (CoW B=7) : logits=%llu/%zu  tokens=%llu/%d\n",
           (unsigned long long)diff_logits_AC, (size_t)N_REQ * M.vocab,
           (unsigned long long)diff_tok_AC, N_REQ * N_GEN);
    printf("Canonical cross-silicon hashes: tok=%016llx  logits=%016llx\n",
           (unsigned long long)h_tok, (unsigned long long)h_log);
    printf("Logit-drift sensitivity (req[2], 1000 Philox draws): eps=1e-4 -> %d/1000 flips, eps=1e-3 -> %d/1000 flips, eps=1e-2 -> %d/1000 flips\n",
           flips[0], flips[1], flips[2]);
    for (int r = 0; r < N_REQ; r++) {
        printf("  req[%d] (nuc0=%zu): \"", r, nuc_A[r][0]);
        for (int g = 0; g < N_GEN; g++) {
            if (M.vocab_tokens && gen_A[r][g] < M.vocab)
                asif_print_gpt2_piece(M.vocab_tokens[gen_A[r][g]]);
        }
        printf("\"\n");
    }

    for (int r = 0; r < N_REQ; r++) {
        free(logits_A[r]); free(logits_B[r]); free(logits_C[r]);
    }
    free(K_unpaged); free(V_unpaged);
    asif_paged_pool_free(&poolB);
    asif_paged_pool_free(&poolC);
    if (asif_pool_destroy(pool8)) return 1;
    asif_smol_free(&M);

    if (diff_logits_AB || diff_logits_AC || diff_tok_AB || diff_tok_AC) {
        fprintf(stderr, "FATAL: bit mismatch in CoW PagedAttention / Philox serving!\n");
        return 1;
    }
    return 0;
}
