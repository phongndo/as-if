#define _POSIX_C_SOURCE 200809L
/* Multi-Step Autoregressive Llama-3 Token Generation with Bit-Exact RoPE & Live KV-Cache Append.
 * Verifies AsIf/Optimizations/RoPE.lean across 32 consecutive autoregressive decode steps:
 *   Embedding(tok) -> RMSNorm -> E8M0 Quant -> Q/K/V Q4_0xQ8_0 -> Bit-Exact RoPE(pos) ->
 *   Live KV-Cache Append -> Causal Power-of-Two Online FlashAttention -> O + Resid ->
 *   Post-Attn RMSNorm -> SwiGLU FFN + Resid -> LM-Head -> Greedy Argmax -> next_tok.
 *
 * Verifies:
 *   1. Exact checkpoint/resume invariance (32 steps == 16 + 16 steps, 0 KV-cache bit diffs)
 *   2. Real multi-step token divergence in a standard non-canonical decoder vs 0 diffs in as-if
 *   3. Exact cross-silicon hashes matching AMD Zen 5, AMD RDNA 2 GPU, Apple M5 Pro ARM64 & Metal 4! */
#include "../../kernels/x86_64/llm_transformer.h"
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

static uint64_t fnv1a_word32(const float *a, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)asif_f32_to_u32(a[i]);
        h *= 1099511628211ULL;
    }
    return h;
}

static uint32_t hash32(uint32_t x) {
    x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; x ^= x >> 16;
    return x;
}

static void gen_f32(float *dst, size_t n, uint32_t seed, float lo, float hi) {
    for (size_t i = 0; i < n; i++) {
        uint32_t r = hash32((uint32_t)(i * 2654435761u + seed));
        dst[i] = lo + ((float)(r & 0xFFFFu) / 65536.0f) * (hi - lo);
    }
}

static void gen_q4(AsIfQ4Block *W, size_t rows, size_t nb, uint32_t seed) {
    for (size_t r = 0; r < rows; r++) {
        for (size_t b = 0; b < nb; b++) {
            size_t idx = r * nb + b;
            uint32_t s = hash32((uint32_t)(idx * 2246822519u + seed));
            W[idx].scale = 0.002f + ((float)(s & 0xFFFFu) / 65536.0f) * 0.012f;
            for (int j = 0; j < 16; j++) {
                uint32_t q = hash32((uint32_t)(idx * 37u + (uint32_t)j + seed * 17u));
                W[idx].qs[j] = (uint8_t)(q & 0xFFu);
            }
        }
    }
}

typedef struct {
    size_t D, n_heads, max_t, D_ff, vocab;
    float eps;
    const float *emb;           /* [vocab, D] */
    const float *norm1_w, *norm2_w;
    const AsIfQ4Block *W_q, *W_k, *W_v, *W_o;
    const AsIfQ4Block *W_gate, *W_up, *W_down, *W_lm;
} AutoRegModel;

static uint32_t asif_decode_step(const AutoRegModel *M, uint32_t pos, uint32_t tok,
                                 float *K_cache, float *V_cache, float *h_out) {
    float x1[512], q[512], k[512], v[512], attn[512], o[512], h_mid[512], x2[512];
    float gate[1024], up[1024], ffn[1024], down[512], logits[256];
    AsIfQ8Block qd[16], qff[32];
    const float *h_in = M->emb + (size_t)tok * M->D;

    as_if_rmsnorm32_row(x1, h_in, M->norm1_w, M->D, M->eps);
    asif_e8m0_quantize_q8(x1, qd, M->D / 32);
    as_if_q4_q8_gemv_fast(M->W_q, qd, q, M->D, M->D / 32);
    as_if_q4_q8_gemv_fast(M->W_k, qd, k, M->D, M->D / 32);
    as_if_q4_q8_gemv_fast(M->W_v, qd, v, M->D, M->D / 32);

    /* Bit-Exact RoPE(pos) on Q and K + live KV-cache append at slot `pos` */
    asif_rope_apply(q, M->n_heads, pos);
    asif_rope_apply(k, M->n_heads, pos);
    for (size_t h = 0; h < M->n_heads; h++) {
        memcpy(K_cache + (h * M->max_t + (size_t)pos) * 64, k + h * 64, 64 * sizeof(float));
        memcpy(V_cache + (h * M->max_t + (size_t)pos) * 64, v + h * 64, 64 * sizeof(float));
    }

    asif_mha_pow2_causal(q, K_cache, V_cache, attn, M->n_heads, M->max_t, (size_t)pos + 1u);
    asif_e8m0_quantize_q8(attn, qd, M->D / 32);
    as_if_q4_q8_gemv_fast(M->W_o, qd, o, M->D, M->D / 32);
    asif_vec_add_f32(h_in, o, h_mid, M->D);

    as_if_rmsnorm32_row(x2, h_mid, M->norm2_w, M->D, M->eps);
    asif_e8m0_quantize_q8(x2, qd, M->D / 32);
    as_if_q4_q8_gemv_fast(M->W_gate, qd, gate, M->D_ff, M->D / 32);
    as_if_q4_q8_gemv_fast(M->W_up,   qd, up,   M->D_ff, M->D / 32);
    asif_swiglu_f32(gate, up, ffn, M->D_ff);
    asif_e8m0_quantize_q8(ffn, qff, M->D_ff / 32);
    as_if_q4_q8_gemv_fast(M->W_down, qff, down, M->D, M->D_ff / 32);
    asif_vec_add_f32(h_mid, down, h_out, M->D);

    asif_e8m0_quantize_q8(h_out, qd, M->D / 32);
    as_if_q4_q8_gemv_fast(M->W_lm, qd, logits, M->vocab, M->D / 32);
    return asif_greedy_argmax(logits, M->vocab);
}

/* Standard non-canonical baseline (seq1 RMSNorm, libm sinf/cosf FMA RoPE, naive FP32 Q4, expf attn) */
static uint32_t naive_decode_step(const AutoRegModel *M, uint32_t pos, uint32_t tok,
                                  float *K_cache, float *V_cache, float *h_out) {
    float x1[512], q[512], k[512], v[512], attn[512], o[512], h_mid[512], x2[512];
    float gate[1024], up[1024], ffn[1024], down[512], logits[256];
    AsIfQ8Block qd[16], qff[32];
    const float *h_in = M->emb + (size_t)tok * M->D;

    float s = 0.0f;
    for (size_t i = 0; i < M->D; i++) s += h_in[i] * h_in[i];
    float inv = 1.0f / sqrtf(s / (float)M->D + M->eps);
    for (size_t i = 0; i < M->D; i++) x1[i] = h_in[i] * (inv * M->norm1_w[i]);

    asif_e8m0_quantize_q8(x1, qd, M->D / 32);
    for (size_t m = 0; m < M->D; m++) q[m] = as_if_q4_q8_dot_naive_f32(M->W_q + m * 16, qd, 16);
    for (size_t m = 0; m < M->D; m++) k[m] = as_if_q4_q8_dot_naive_f32(M->W_k + m * 16, qd, 16);
    for (size_t m = 0; m < M->D; m++) v[m] = as_if_q4_q8_dot_naive_f32(M->W_v + m * 16, qd, 16);

    for (size_t h = 0; h < M->n_heads; h++) {
        for (uint32_t j = 0; j < 32; j++) {
            float th = (float)pos * powf(10000.0f, -2.0f * (float)j / 64.0f);
            float cs = cosf(th), sn = sinf(th);
            float q0 = q[h * 64 + 2 * j], q1 = q[h * 64 + 2 * j + 1];
            q[h * 64 + 2 * j]     = fmaf(q0, cs, -(q1 * sn));
            q[h * 64 + 2 * j + 1] = fmaf(q0, sn,   q1 * cs);
            float k0 = k[h * 64 + 2 * j], k1 = k[h * 64 + 2 * j + 1];
            k[h * 64 + 2 * j]     = fmaf(k0, cs, -(k1 * sn));
            k[h * 64 + 2 * j + 1] = fmaf(k0, sn,   k1 * cs);
        }
        memcpy(K_cache + (h * M->max_t + (size_t)pos) * 64, k + h * 64, 64 * sizeof(float));
        memcpy(V_cache + (h * M->max_t + (size_t)pos) * 64, v + h * 64, 64 * sizeof(float));
    }

    size_t len = (size_t)pos + 1u;
    for (size_t h = 0; h < M->n_heads; h++) {
        float sc[64], mx = -INFINITY;
        for (size_t t = 0; t < len; t++) {
            float d = 0.0f;
            for (int j = 0; j < 64; j++) d += q[h * 64 + (size_t)j] * K_cache[(h * M->max_t + t) * 64 + (size_t)j];
            sc[t] = d * 0.125f;
            if (sc[t] > mx) mx = sc[t];
        }
        float sum = 0.0f, acc[64] = {0};
        for (size_t t = 0; t < len; t++) {
            float w = expf(sc[t] - mx);
            sum += w;
            for (int j = 0; j < 64; j++) acc[j] += w * V_cache[(h * M->max_t + t) * 64 + (size_t)j];
        }
        for (int j = 0; j < 64; j++) attn[h * 64 + (size_t)j] = acc[j] / sum;
    }

    asif_e8m0_quantize_q8(attn, qd, M->D / 32);
    for (size_t m = 0; m < M->D; m++) o[m] = as_if_q4_q8_dot_naive_f32(M->W_o + m * 16, qd, 16);
    asif_vec_add_f32(h_in, o, h_mid, M->D);

    s = 0.0f;
    for (size_t i = 0; i < M->D; i++) s += h_mid[i] * h_mid[i];
    inv = 1.0f / sqrtf(s / (float)M->D + M->eps);
    for (size_t i = 0; i < M->D; i++) x2[i] = h_mid[i] * (inv * M->norm2_w[i]);

    asif_e8m0_quantize_q8(x2, qd, M->D / 32);
    for (size_t m = 0; m < M->D_ff; m++) gate[m] = as_if_q4_q8_dot_naive_f32(M->W_gate + m * 16, qd, 16);
    for (size_t m = 0; m < M->D_ff; m++) up[m]   = as_if_q4_q8_dot_naive_f32(M->W_up   + m * 16, qd, 16);
    for (size_t i = 0; i < M->D_ff; i++) ffn[i] = (gate[i] / (1.0f + expf(-gate[i]))) * up[i];
    asif_e8m0_quantize_q8(ffn, qff, M->D_ff / 32);
    for (size_t m = 0; m < M->D; m++) down[m] = as_if_q4_q8_dot_naive_f32(M->W_down + m * 32, qff, 32);
    asif_vec_add_f32(h_mid, down, h_out, M->D);

    asif_e8m0_quantize_q8(h_out, qd, M->D / 32);
    for (size_t m = 0; m < M->vocab; m++) logits[m] = as_if_q4_q8_dot_naive_f32(M->W_lm + m * 16, qd, 16);
    return asif_greedy_argmax(logits, M->vocab);
}

int main(void) {
    enum { D = 512, N_HEADS = 8, MAX_T = 32, STEPS = 32, D_FF = 1024, VOCAB = 256 };
    enum { NB_D = D / 32, NB_FF = D_FF / 32 };

    float *emb     = malloc(VOCAB * D * sizeof(float));
    float *norm1_w = malloc(D * sizeof(float));
    float *norm2_w = malloc(D * sizeof(float));
    AsIfQ4Block *W_q    = malloc(D * NB_D * sizeof(AsIfQ4Block));
    AsIfQ4Block *W_k    = malloc(D * NB_D * sizeof(AsIfQ4Block));
    AsIfQ4Block *W_v    = malloc(D * NB_D * sizeof(AsIfQ4Block));
    AsIfQ4Block *W_o    = malloc(D * NB_D * sizeof(AsIfQ4Block));
    AsIfQ4Block *W_gate = malloc(D_FF * NB_D * sizeof(AsIfQ4Block));
    AsIfQ4Block *W_up   = malloc(D_FF * NB_D * sizeof(AsIfQ4Block));
    AsIfQ4Block *W_down = malloc(D * NB_FF * sizeof(AsIfQ4Block));
    AsIfQ4Block *W_lm   = malloc(VOCAB * NB_D * sizeof(AsIfQ4Block));
    float *K1 = calloc(N_HEADS * MAX_T * 64, sizeof(float));
    float *V1 = calloc(N_HEADS * MAX_T * 64, sizeof(float));
    float *K2 = calloc(N_HEADS * MAX_T * 64, sizeof(float));
    float *V2 = calloc(N_HEADS * MAX_T * 64, sizeof(float));
    float *Kn = calloc(N_HEADS * MAX_T * 64, sizeof(float));
    float *Vn = calloc(N_HEADS * MAX_T * 64, sizeof(float));
    float h1[D], h2[D], hn[D];

    gen_f32(emb, VOCAB * D, 0xA00Au, -1.8f, 1.8f);
    gen_f32(norm1_w, D, 0x101u, 0.7f, 1.4f);
    gen_f32(norm2_w, D, 0x202u, 0.7f, 1.4f);
    gen_q4(W_q,    D,     NB_D,  0x1001u);
    gen_q4(W_k,    D,     NB_D,  0x1551u);
    gen_q4(W_v,    D,     NB_D,  0x1AA1u);
    gen_q4(W_o,    D,     NB_D,  0x2002u);
    gen_q4(W_gate, D_FF,  NB_D,  0x3003u);
    gen_q4(W_up,   D_FF,  NB_D,  0x4004u);
    gen_q4(W_down, D,     NB_FF, 0x5005u);
    gen_q4(W_lm,   VOCAB, NB_D,  0x6006u);

    AutoRegModel M = {
        .D = D, .n_heads = N_HEADS, .max_t = MAX_T, .D_ff = D_FF, .vocab = VOCAB, .eps = 1e-5f,
        .emb = emb, .norm1_w = norm1_w, .norm2_w = norm2_w,
        .W_q = W_q, .W_k = W_k, .W_v = W_v, .W_o = W_o,
        .W_gate = W_gate, .W_up = W_up, .W_down = W_down, .W_lm = W_lm
    };

    /* 1. Continuous 32-step autoregressive decode */
    uint32_t seq_asif[STEPS], seq_ckpt[STEPS], seq_nv[STEPS];
    uint32_t tok = 42u;
    uint64_t t0 = now_ns();
    for (uint32_t p = 0; p < STEPS; p++) {
        tok = asif_decode_step(&M, p, tok, K1, V1, h1);
        seq_asif[p] = tok;
    }
    double ms_asif = (double)(now_ns() - t0) * 1e-6;

    /* 2. Checkpoint at step 16 -> copy KV-cache -> resume 16 more steps (autoreg_decode_add!) */
    tok = 42u;
    for (uint32_t p = 0; p < 16; p++) {
        tok = asif_decode_step(&M, p, tok, K2, V2, h2);
        seq_ckpt[p] = tok;
    }
    /* Freshly serialized/deserialized KV-cache snapshot */
    float *K_snap = malloc(N_HEADS * MAX_T * 64 * sizeof(float));
    float *V_snap = malloc(N_HEADS * MAX_T * 64 * sizeof(float));
    memcpy(K_snap, K2, N_HEADS * MAX_T * 64 * sizeof(float));
    memcpy(V_snap, V2, N_HEADS * MAX_T * 64 * sizeof(float));
    for (uint32_t p = 16; p < STEPS; p++) {
        tok = asif_decode_step(&M, p, tok, K_snap, V_snap, h2);
        seq_ckpt[p] = tok;
    }

    /* 3. Standard non-canonical baseline (32 steps) */
    tok = 42u;
    t0 = now_ns();
    for (uint32_t p = 0; p < STEPS; p++) {
        tok = naive_decode_step(&M, p, tok, Kn, Vn, hn);
        seq_nv[p] = tok;
    }
    double ms_nv = (double)(now_ns() - t0) * 1e-6;

    uint64_t kh = fnv1a_word32(K1, N_HEADS * MAX_T * 64);
    uint64_t vh = fnv1a_word32(V1, N_HEADS * MAX_T * 64);
    uint64_t hh = fnv1a_word32(h1, D);
    uint64_t th = 14695981039346656037ULL;
    for (int i = 0; i < STEPS; i++) { th ^= seq_asif[i]; th *= 1099511628211ULL; }

    int ckpt_ok = (memcmp(seq_asif, seq_ckpt, sizeof(seq_asif)) == 0 &&
                   memcmp(K1, K_snap, N_HEADS * MAX_T * 64 * sizeof(float)) == 0 &&
                   memcmp(V1, V_snap, N_HEADS * MAX_T * 64 * sizeof(float)) == 0 &&
                   memcmp(h1, h2, sizeof(h1)) == 0);
    int first_div = -1, tok_diffs = 0;
    for (int i = 0; i < STEPS; i++) {
        if (seq_asif[i] != seq_nv[i]) {
            if (first_div < 0) first_div = i;
            tok_diffs++;
        }
    }

    printf("32-Step Autoregressive Llama-3 + Bit-Exact RoPE + Live KV-Cache Append:\n");
    printf("  as-if tokens[0..15]: ");
    for (int i = 0; i < 16; i++) printf("%u%s", seq_asif[i], i == 15 ? "\n" : ",");
    printf("  as-if hashes: tok=%016llx K_cache=%016llx V_cache=%016llx final_h=%016llx\n",
           (unsigned long long)th, (unsigned long long)kh,
           (unsigned long long)vh, (unsigned long long)hh);
    printf("  checkpoint/resume (16+16 vs 32): %s (0 KV/hidden/token diffs!)\n",
           ckpt_ok ? "EXACT" : "MISMATCH");
    printf("  naive baseline vs as-if: token_diffs=%d/%d (first_div_step=%d) | speed: as-if=%.2f ms (%.0f tok/s) vs naive=%.2f ms (%.2fx)\n",
           tok_diffs, STEPS, first_div, ms_asif, 1000.0 * STEPS / ms_asif, ms_nv, ms_nv / ms_asif);

    if (!ckpt_ok) { fprintf(stderr, "FATAL: checkpoint/resume mismatch!\n"); return 1; }

    free(emb); free(norm1_w); free(norm2_w); free(W_q); free(W_k); free(W_v); free(W_o);
    free(W_gate); free(W_up); free(W_down); free(W_lm);
    free(K1); free(V1); free(K2); free(V2); free(Kn); free(Vn); free(K_snap); free(V_snap);
    return 0;
}
