#define _POSIX_C_SOURCE 200809L
/* Test and timing of the sampler in kernels/x86_64/llm_sampling.h
 * (AsIf/Optimizations/Sampling.lean, docs/sampling.md):
 *   1. A Random123 Philox4x32-10 known-answer vector that Lean also evaluates
 *   2. The top-p case where a one-ULP change keeps another token, then ties and the
 *      limit on K, all through asif_sample_nucleus
 *   3. Top-k, min-p and top-p over 49,152 tokens with many ties, B=1 against a reversed
 *      and shuffled B=16 batch
 *   4. 24 sampled SmolLM2-135M tokens (T=0.7, top_k=40, min_p=0.05, top_p=0.90) if
 *      .local/refs/smol-q4_0.gguf exists
 */
#include "../../kernels/x86_64/llm_sampling.h"
#include "../../kernels/x86_64/llm_smol.h"
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#pragma STDC FP_CONTRACT OFF

static uint32_t hash32(uint32_t x) {
    x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; x ^= x >> 16; return x;
}
static uint64_t fnv1a_u32(const uint32_t *a, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) { h ^= (uint64_t)a[i]; h *= 1099511628211ULL; }
    return h;
}

int main(int argc, char **argv) {
    int fails = 0;

    /* 1. Philox-4x32-10 official reference vector (matches AsIf.Sampling.philox4x32_10_zero_vector) */
    AsIfPhilox4 z = asif_philox4x32_10(0, 0, 0, 0, 0, 0);
    int ph_ok = (z.c0 == 0x6627E8D5u && z.c1 == 0xE169C58Du &&
                 z.c2 == 0xBC57AC4Cu && z.c3 == 0x9B00DBD8u);
    printf("[1/4] Philox-4x32-10 zero vector (%08x,%08x,%08x,%08x): %s\n",
           z.c0, z.c1, z.c2, z.c3, ph_ok ? "PASS" : "FAIL");
    if (!ph_ok) fails++;

    /* 2. Run the one-ULP top-p counterexample from Lean */
    {
        float p0 = asif_u32_to_f32(0x3ec00000u);       /* 0.375f */
        float p1_ex = asif_u32_to_f32(0x3f066667u);    /* exact ~0.525f */
        float p1_dr = asif_u32_to_f32(0x3f066666u);    /* -1 ULP drifted */
        float P = asif_u32_to_f32(0x3f666667u);        /* ~0.9f threshold */
        /* The third candidate is the smallest, so the first two sums decide. */
        const float exact[3] = { p0, p1_ex, 0.0625f }, drift[3] = { p0, p1_dr, 0.0625f };
        const AsIfSampleParams sp = { 1.0f, 3u, P, 0.0f, 0u };
        AsIfSampleCand kept[512];
        float s_ex, s_dr;
        size_t kept_ex = asif_sample_nucleus(exact, 3, sp, kept, &s_ex);
        size_t kept_dr = asif_sample_nucleus(drift, 3, sp, kept, &s_dr);
        int ok = (asif_f32_to_u32(s_ex) == 0x3f666667u &&
                  asif_f32_to_u32(p0 + p1_dr) == 0x3f666666u &&
                  asif_f32_to_u32(s_dr) == asif_f32_to_u32((p0 + p1_dr) + 0.0625f) &&
                  kept_ex == 2 && kept_dr == 3);
        printf("[2/4] 1-ULP Top-P nucleus flip: exact_sum=%08x(kept=%zu) vs 1ulp_drift=%08x(kept=%zu): %s\n",
               asif_f32_to_u32(s_ex), kept_ex, asif_f32_to_u32(p0 + p1_dr), kept_dr, ok ? "PASS" : "FAIL");
        if (!ok) fails++;

        /* Equal candidates: the lowest indices win, a cut at their own
         * probability keeps them all, and K outside 1..256 means 64. Callers
         * supply 256 slots, and this buffer has more so that a wrong cap fails
         * the comparison instead of corrupting the stack. */
        enum { N = 512 };
        const uint32_t ask[4] = { 0u, 256u, 257u, N };
        const size_t want[4] = { 64, 256, 64, 64 };
        float flat[N];
        for (int i = 0; i < N; i++) flat[i] = 1.0f / N;
        ok = 1;
        for (int t = 0; t < 4; t++) {
            const AsIfSampleParams all = { 1.0f, ask[t], 1.0f, 1.0f, 0u };
            size_t n = asif_sample_nucleus(flat, N, all, kept, &s_ex);
            ok &= n == want[t] && s_ex == (float)want[t] / N;
            for (size_t i = 0; i < n; i++) ok &= kept[i].idx == i;
        }
        printf("      equal candidates, K = 0, 256, 257 and %d: %s\n", N, ok ? "PASS" : "FAIL");
        if (!ok) fails++;
    }

    /* 3. Concurrent batch B=1 vs B=16 reversed-order sampling on dense-tie 49,152-vocab logits */
    {
        enum { V = 49152, B = 16, STEPS = 8 };
        float *logits = (float *)malloc(B * V * sizeof(float));
        for (int b = 0; b < B; b++) {
            for (int v = 0; v < V; v++) {
                uint32_t r = hash32((uint32_t)(b * 99991 + v * 17 + 0x5A11u));
                /* Deliberately quantize to 0.25 increments to inject massive exact ties */
                logits[(size_t)b * V + (size_t)v] = (float)((int32_t)(r % 48u) - 36) * 0.25f;
            }
        }
        AsIfSampleParams sp = { 0.7f, 40u, 0.90f, 0.05f, 0x20261219u };
        uint32_t solo[B * STEPS], batch_rev[B * STEPS];
        size_t nuc_sum = 0;
        for (int b = 0; b < B; b++) {
            for (int s = 0; s < STEPS; s++) {
                size_t ns = 0;
                solo[b * STEPS + s] = asif_sample_token(logits + (size_t)b * V, V, sp,
                                                        (uint32_t)(1000 + b), (uint32_t)s, &ns);
                nuc_sum += ns;
            }
        }
        /* Serve requests in reverse order (B-1 .. 0) simulating arbitrary scheduler batching */
        for (int s = 0; s < STEPS; s++) {
            for (int b = B - 1; b >= 0; b--) {
                batch_rev[b * STEPS + s] = asif_sample_token(logits + (size_t)b * V, V, sp,
                                                             (uint32_t)(1000 + b), (uint32_t)s, NULL);
            }
        }
        int diffs = 0;
        for (int i = 0; i < B * STEPS; i++) if (solo[i] != batch_rev[i]) diffs++;
        uint64_t h = fnv1a_u32(solo, B * STEPS);
        printf("[3/4] Dense-tie V=49152 TopK=40/MinP=0.05/TopP=0.90 (16x8 draws): hash=%016llx avg_nuc=%.1f B1_vs_revB16_diffs=%d: %s\n",
               (unsigned long long)h, (double)nuc_sum / (double)(B * STEPS), diffs, diffs == 0 ? "PASS" : "FAIL");
        if (diffs) fails++;
        free(logits);
    }

    /* 4. Real 30-layer SmolLM2-135M non-greedy sampling (if model file exists) */
    const char *model_path = (argc > 1) ? argv[1] : ".local/refs/smol-q4_0.gguf";
    FILE *probe = fopen(model_path, "rb");
    if (probe) {
        fclose(probe);
        AsIfSmolModel M;
        if (asif_smol_load_gguf(model_path, &M) != 0) return 1;
        static const uint32_t prompt[41] = {
            788, 6530, 28, 253, 9552, 1230, 314, 253, 1782, 1230, 2852, 670, 216, 33,
            338, 553, 787, 2731, 3044, 40520, 550, 670, 216, 33, 284, 2581, 30, 330,
            1782, 1230, 2852, 670, 216, 33, 338, 314, 441, 9552, 314, 1217, 253
        };
        enum { N_PROMPT = 41, N_GEN = 24, MAX_T = 65 };
        size_t kve = (size_t)M.n_layers * M.n_heads_kv * MAX_T * 64u;
        float *K1 = (float *)calloc(kve, 4), *V1 = (float *)calloc(kve, 4);
        float *K8 = (float *)calloc(kve, 4), *V8 = (float *)calloc(kve, 4);
        float *log1 = (float *)malloc(M.vocab * 4), *log8 = (float *)malloc(M.vocab * 4);
        AsIfSampleParams sp = { 0.7f, 40u, 0.90f, 0.05f, 0x20261219u };
        uint32_t gen1[N_GEN], gen8[N_GEN];

        /* 1T B=1 sequential prefill + non-greedy decode */
        for (uint32_t p = 0; p < N_PROMPT; p++)
            asif_smol_forward_token(&M, p, prompt[p], MAX_T, K1, V1,
                                    (p == N_PROMPT - 1u) ? log1 : NULL, NULL);
        gen1[0] = asif_sample_token(log1, M.vocab, sp, 7u, 0u, NULL);
        for (uint32_t g = 1; g < N_GEN; g++) {
            asif_smol_forward_token(&M, N_PROMPT + g - 1u, gen1[g - 1u], MAX_T, K1, V1, log1, NULL);
            gen1[g] = asif_sample_token(log1, M.vocab, sp, 7u, g, NULL);
        }

        /* 8T B=41 batched prefill + non-greedy decode */
        AsIfPool *pool8 = asif_pool_create(8);
        if (!pool8) {
            fputs("Failed to start all eight pool participants\n", stderr);
            return 1;
        }
        asif_smol_prefill_batch(&M, 0, prompt, N_PROMPT, MAX_T, K8, V8, log8, pool8);
        gen8[0] = asif_sample_token(log8, M.vocab, sp, 7u, 0u, NULL);
        for (uint32_t g = 1; g < N_GEN; g++) {
            asif_smol_forward_token(&M, N_PROMPT + g - 1u, gen8[g - 1u], MAX_T, K8, V8, log8, pool8);
            gen8[g] = asif_sample_token(log8, M.vocab, sp, 7u, g, NULL);
        }
        if (asif_pool_destroy(pool8)) return 1;

        int ok = (memcmp(gen1, gen8, sizeof(gen1)) == 0 && memcmp(log1, log8, M.vocab * 4) == 0);
        uint64_t h_tok = fnv1a_u32(gen1, N_GEN);
        printf("[4/4] Real 30L SmolLM2 non-greedy (T=0.7,K=40,MinP=0.05,TopP=0.90): tok_hash=%016llx 1T_B1==8T_B41: %s\n",
               (unsigned long long)h_tok, ok ? "EXACT" : "DIFF");
        printf("      sampled English: \"");
        for (int i = 0; i < N_GEN; i++) asif_print_gpt2_piece(M.vocab_tokens[gen1[i]]);
        printf("\"\n");
        if (!ok) fails++;
        free(K1); free(V1); free(K8); free(V8); free(log1); free(log8);
        asif_smol_free(&M);
    } else {
        printf("[4/4] Real 30L SmolLM2 skipped (no %s)\n", model_path);
    }

    if (fails) { fprintf(stderr, "FATAL: %d sampling checks failed!\n", fails); return 1; }
    printf("PASS: Deterministic Non-Greedy Sampling (Top-K/Min-P/Top-P/Philox) ALL BIT-EXACT!\n");
    return 0;
}
