/* Bit-Exact Deterministic Non-Greedy LLM Sampling (`as-if`).
 *
 * Formally grounded in `AsIf/Optimizations/Sampling.lean`:
 *   1. Exact Salmon et al. (SC'11) Philox-4x32-10 counter-based PRNG
 *      keyed by `(seed, req_id, step)` — 100% batch-size and schedule-invariant!
 *   2. Exact 24-bit dyadic uniform draw `u = (w0 >> 8) * 2^-24` (`philox_uniform24_exact_f32`:
 *      zero rounding error on every IEEE-754 binary32 CPU/GPU/TPU!).
 *   3. Temperature scaling -> Power-of-Two Scale-Invariant Softmax (zero vendor libm expf!)
 *      -> Canonical Top-K (score desc, token_id asc tie-breaking) -> Min-P -> Top-P Nucleus
 *      -> Exact CDF inversion (`sampleCDF_lt_length`).
 */
#ifndef AS_IF_LLM_SAMPLING_H
#define AS_IF_LLM_SAMPLING_H

#include "llm_transformer.h"
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>

#pragma STDC FP_CONTRACT OFF

typedef struct {
    uint32_t c0, c1, c2, c3;
} AsIfPhilox4;

/* Official Random123 Philox-4x32-10 matching AsIf.Sampling.philox4x32_10 bit-for-bit! */
static inline AsIfPhilox4 asif_philox4x32_10(uint32_t c0, uint32_t c1,
                                             uint32_t c2, uint32_t c3,
                                             uint32_t k0, uint32_t k1) {
    const uint64_t M0 = 0xD2511F53ULL;
    const uint64_t M1 = 0xCD9E8D57ULL;
    const uint32_t W0 = 0x9E3779B9u;
    const uint32_t W1 = 0xBB67AE85u;
    for (int r = 0; r < 10; r++) {
        uint64_t p0 = M0 * (uint64_t)c0;
        uint64_t p1 = M1 * (uint64_t)c2;
        uint32_t lo0 = (uint32_t)p0, hi0 = (uint32_t)(p0 >> 32);
        uint32_t lo1 = (uint32_t)p1, hi1 = (uint32_t)(p1 >> 32);
        c0 = hi1 ^ c1 ^ k0;
        c1 = lo1;
        c2 = hi0 ^ c3 ^ k1;
        c3 = lo0;
        k0 += W0;
        k1 += W1;
    }
    return (AsIfPhilox4){ c0, c1, c2, c3 };
}

/* Exact 24-bit dyadic uniform float in [0, 1): zero rounding error across all hardware! */
static inline float asif_philox_uniform_f32(uint32_t seed, uint32_t req_id, uint32_t step) {
    AsIfPhilox4 out = asif_philox4x32_10(step, req_id, 0u, 0u, seed, 0u);
    uint32_t num24 = out.c0 >> 8;
    return (float)num24 * asif_u32_to_f32(0x33800000u); /* * 2^-24, exact! */
}

typedef struct {
    float prob;
    uint32_t idx;
} AsIfSampleCand;

static inline int asif_cand_better(AsIfSampleCand a, AsIfSampleCand b) {
    return (a.prob > b.prob) || (a.prob == b.prob && a.idx < b.idx);
}

/* Exact binary32 Power-of-Two Online Softmax with Temperature scaling (zero vendor expf!).
 * Uses chunk size 16 and exact tree16 reduction so probabilities are bit-exact across
 * AMD Zen 5, AMD RDNA 2, Apple M5 Pro ARM64 & Metal 4, NVIDIA CUDA, and Google TPU! */
static inline void asif_softmax_temp_pow2(const float *restrict logits, float *restrict probs,
                                          size_t vocab, float inv_temp) {
    const float log2e = asif_u32_to_f32(0x3fb8aa3bu);
    size_t n_chunks = (vocab + 15u) >> 4;
    int *chunk_e = (int *)malloc(n_chunks * sizeof(int));
    int run_e = 0;
    float run_sum = 0.0f;
    for (size_t ci = 0; ci < n_chunks; ci++) {
        size_t base = ci * 16u;
        int tn[16];
        float tw[16];
        int ce = -1000000;
        for (int k = 0; k < 16; k++) {
            if (base + (size_t)k < vocab) {
                float sc = logits[base + (size_t)k] * inv_temp;
                float t  = sc * log2e;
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
            if (base + (size_t)k < vocab) {
                tw[k] = asif_scale_pow2_down(tw[k], ce - tn[k]);
                probs[base + (size_t)k] = tw[k];
            }
        }
        chunk_e[ci] = ce;
        float csum = asif_tree16_sum(tw);
        if (ci == 0) {
            run_e = ce;
            run_sum = csum;
        } else if (run_e <= ce) {
            run_sum = asif_scale_pow2_down(run_sum, ce - run_e) + csum;
            run_e = ce;
        } else {
            run_sum = run_sum + asif_scale_pow2_down(csum, run_e - ce);
        }
    }
    float inv = 1.0f / run_sum;
    for (size_t ci = 0; ci < n_chunks; ci++) {
        size_t base = ci * 16u;
        float inv_s = asif_scale_pow2_down(inv, run_e - chunk_e[ci]);
        for (int k = 0; k < 16 && base + (size_t)k < vocab; k++)
            probs[base + (size_t)k] = probs[base + (size_t)k] * inv_s;
    }
    free(chunk_e);
}

/* Deterministic Top-K insertion maintaining strict canonical order (prob desc, idx asc). */
static inline void asif_topk_insert(AsIfSampleCand *buf, size_t *len, size_t k, AsIfSampleCand c) {
    size_t n = *len;
    if (n == k && !asif_cand_better(c, buf[k - 1u])) return;
    size_t pos = n;
    while (pos > 0 && asif_cand_better(c, buf[pos - 1u])) pos--;
    if (pos >= k) return;
    size_t nn = (n < k) ? (n + 1u) : k;
    for (size_t j = nn - 1u; j > pos; j--) buf[j] = buf[j - 1u];
    buf[pos] = c;
    *len = nn;
}

typedef struct {
    float temperature; /* > 0.0f (<= 0.0f -> deterministic greedy argmax) */
    uint32_t top_k;    /* >= 1, <= 256 (0 -> full top_k=64) */
    float top_p;       /* in (0, 1] */
    float min_p;       /* in [0, 1] */
    uint32_t seed;
} AsIfSampleParams;

/* Complete Bit-Exact Non-Greedy Sampler:
 *   Temperature -> Power-of-Two Softmax -> Canonical Top-K -> Min-P -> Top-P Nucleus
 *   -> Renormalize -> Philox-4x32-10 Uniform(seed, req_id, step) -> Exact CDF Inversion! */
static inline uint32_t asif_sample_token(const float *restrict logits, size_t vocab,
                                         AsIfSampleParams P, uint32_t req_id, uint32_t step,
                                         size_t *out_nucleus_size) {
    if (P.temperature <= 0.0f) {
        if (out_nucleus_size) *out_nucleus_size = 1u;
        return asif_greedy_argmax(logits, vocab);
    }
    size_t K = (P.top_k == 0u || P.top_k > 256u) ? 64u : (size_t)P.top_k;
    if (K > vocab) K = vocab;

    float *probs = (float *)malloc(vocab * sizeof(float));
    float inv_temp = 1.0f / P.temperature;
    asif_softmax_temp_pow2(logits, probs, vocab, inv_temp);

    /* 1. Canonical Top-K with exact lowest-index tie-breaking */
    AsIfSampleCand topk[256];
    size_t len = 0;
    for (size_t i = 0; i < vocab; i++)
        asif_topk_insert(topk, &len, K, (AsIfSampleCand){ probs[i], (uint32_t)i });
    free(probs);

    /* 2. Min-P filter: keep token iff prob >= min_p * topk[0].prob (always keeps topk[0]) */
    float min_cut = P.min_p * topk[0].prob;
    size_t n_minp = 1u;
    for (size_t i = 1; i < len; i++) {
        if (topk[i].prob >= min_cut) topk[n_minp++] = topk[i];
    }

    /* 3. Top-P nucleus prefix cutoff (always keeps at least 1 token) */
    size_t n_nuc = 0;
    float cum = 0.0f;
    for (size_t i = 0; i < n_minp; i++) {
        cum = cum + topk[i].prob;
        n_nuc = i + 1u;
        if (cum >= P.top_p) break;
    }
    if (out_nucleus_size) *out_nucleus_size = n_nuc;

    /* 4. Exact Philox-4x32-10 uniform draw scaled to [0, cum) + exact CDF inversion */
    float u = asif_philox_uniform_f32(P.seed, req_id, step);
    float target = u * cum;
    float acc = 0.0f;
    for (size_t i = 0; i + 1u < n_nuc; i++) {
        acc = acc + topk[i].prob;
        if (target < acc) return topk[i].idx;
    }
    return topk[n_nuc - 1u].idx;
}

#endif
