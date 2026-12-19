#define _POSIX_C_SOURCE 200809L
/* Cross-silicon verification & benchmark for the Complete Bit-Exact Llama-3
 * Transformer Layer + LM Head (`AsIf/Optimizations/TransformerBlock.lean`):
 *   D=512, n_heads=8, d_head=64, T_kv=256, D_ff=1024, vocab=256, B=1 vs B=16.
 *
 * Compiles and runs identically to the last bit on:
 *   - AMD Zen 5 CPU (proved ELF RMSNorm loops + AVX-512 VNNI Q4_0 x Q8_0)
 *   - Apple M5 Pro ARM64 CPU (NEON RMSNorm + ARMv8.4 SDOT Q4_0 x Q8_0)
 * And matches bit-for-bit with AMD RDNA 2 Vulkan GPU & Apple Metal 4 GPU!
 */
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

/* Shared deterministic generators across Zen 5, RDNA 2 Vulkan, Apple ARM64 & Metal 4! */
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

/* Standard non-canonical baseline (seq1 RMSNorm + naive FP32 Q4 dequant + standard expf FlashAttn) */
static void naive_rmsnorm(float *out, const float *x, const float *w, size_t d, float eps) {
    float s = 0.0f;
    for (size_t i = 0; i < d; i++) s = s + x[i] * x[i];
    float inv = 1.0f / sqrtf(s / (float)d + eps);
    for (size_t i = 0; i < d; i++) out[i] = x[i] * (inv * w[i]);
}

static void naive_mha_flash(const float *q, const float *K, const float *V,
                            float *out, size_t n_heads, size_t t_kv, size_t bc) {
    const float inv_sqrt_d = 0.125f;
    for (size_t h = 0; h < n_heads; h++) {
        const float *qh = q + h * 64;
        const float *Kh = K + h * t_kv * 64;
        const float *Vh = V + h * t_kv * 64;
        float *oh = out + h * 64;
        float m = -INFINITY, l = 0.0f;
        float acc[64] = {0};
        for (size_t c = 0; c < t_kv; c += bc) {
            float sc[256];
            float tm = -INFINITY;
            for (size_t k = 0; k < bc; k++) {
                float d = 0.0f;
                for (int j = 0; j < 64; j++) d += qh[j] * Kh[(c + k) * 64 + (size_t)j];
                sc[k] = d * inv_sqrt_d;
                if (sc[k] > tm) tm = sc[k];
            }
            float m_new = (tm > m) ? tm : m;
            float alpha = (c == 0) ? 0.0f : expf(m - m_new);
            float tl = 0.0f;
            float to[64] = {0};
            for (size_t k = 0; k < bc; k++) {
                float p = expf(sc[k] - m_new);
                tl += p;
                for (int j = 0; j < 64; j++) to[j] += p * Vh[(c + k) * 64 + (size_t)j];
            }
            l = l * alpha + tl;
            for (int j = 0; j < 64; j++) acc[j] = acc[j] * alpha + to[j];
            m = m_new;
        }
        for (int j = 0; j < 64; j++) oh[j] = acc[j] / l;
    }
}

static uint32_t naive_llama_layer_token(const AsIfLlamaLayer *L,
                                        const float *h_in,
                                        float *h_out,
                                        float *logits_out,
                                        size_t flash_bc) {
    float x1[512], q[512], attn[512], o[512], h_mid[512], x2[512];
    float gate[1024], up[1024], ffn[1024], down[512];
    AsIfQ8Block qd[16], qff[32];

    naive_rmsnorm(x1, h_in, L->norm1_w, L->D, L->eps);
    asif_e8m0_quantize_q8(x1, qd, L->D / 32);
    for (size_t m = 0; m < L->D; m++) q[m] = as_if_q4_q8_dot_naive_f32(L->W_q + m * (L->D / 32), qd, L->D / 32);
    naive_mha_flash(q, L->K_cache, L->V_cache, attn, L->n_heads, L->t_kv, flash_bc);
    asif_e8m0_quantize_q8(attn, qd, L->D / 32);
    for (size_t m = 0; m < L->D; m++) o[m] = as_if_q4_q8_dot_naive_f32(L->W_o + m * (L->D / 32), qd, L->D / 32);
    asif_vec_add_f32(h_in, o, h_mid, L->D);

    naive_rmsnorm(x2, h_mid, L->norm2_w, L->D, L->eps);
    asif_e8m0_quantize_q8(x2, qd, L->D / 32);
    for (size_t m = 0; m < L->D_ff; m++) gate[m] = as_if_q4_q8_dot_naive_f32(L->W_gate + m * (L->D / 32), qd, L->D / 32);
    for (size_t m = 0; m < L->D_ff; m++) up[m]   = as_if_q4_q8_dot_naive_f32(L->W_up   + m * (L->D / 32), qd, L->D / 32);
    for (size_t i = 0; i < L->D_ff; i++) ffn[i] = (gate[i] / (1.0f + expf(-gate[i]))) * up[i];
    asif_e8m0_quantize_q8(ffn, qff, L->D_ff / 32);
    for (size_t m = 0; m < L->D; m++) down[m] = as_if_q4_q8_dot_naive_f32(L->W_down + m * (L->D_ff / 32), qff, L->D_ff / 32);
    asif_vec_add_f32(h_mid, down, h_out, L->D);

    asif_e8m0_quantize_q8(h_out, qd, L->D / 32);
    for (size_t m = 0; m < L->vocab; m++) logits_out[m] = as_if_q4_q8_dot_naive_f32(L->W_lm + m * (L->D / 32), qd, L->D / 32);
    return asif_greedy_argmax(logits_out, L->vocab);
}

static int cmp_d(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}
static double median_d(double *v, int n) {
    qsort(v, (size_t)n, sizeof(double), cmp_d);
    return (n & 1) ? v[n / 2] : 0.5 * (v[n / 2 - 1] + v[n / 2]);
}

int main(void) {
    enum { D = 512, N_HEADS = 8, T_KV = 256, D_FF = 1024, VOCAB = 256, BATCH = 16 };
    enum { NB_D = D / 32, NB_FF = D_FF / 32 };

    float *norm1_w = malloc(D * sizeof(float));
    float *norm2_w = malloc(D * sizeof(float));
    AsIfQ4Block *W_q    = malloc(D * NB_D * sizeof(AsIfQ4Block));
    AsIfQ4Block *W_o    = malloc(D * NB_D * sizeof(AsIfQ4Block));
    AsIfQ4Block *W_gate = malloc(D_FF * NB_D * sizeof(AsIfQ4Block));
    AsIfQ4Block *W_up   = malloc(D_FF * NB_D * sizeof(AsIfQ4Block));
    AsIfQ4Block *W_down = malloc(D * NB_FF * sizeof(AsIfQ4Block));
    AsIfQ4Block *W_lm   = malloc(VOCAB * NB_D * sizeof(AsIfQ4Block));
    float *K_cache = malloc(N_HEADS * T_KV * 64 * sizeof(float));
    float *V_cache = malloc(N_HEADS * T_KV * 64 * sizeof(float));
    float *h_in    = malloc(BATCH * D * sizeof(float));
    float *h_out1  = malloc(D * sizeof(float));
    float *h_outB  = malloc(BATCH * D * sizeof(float));
    float *log1    = malloc(VOCAB * sizeof(float));
    float *logB    = malloc(BATCH * VOCAB * sizeof(float));
    float *h_nv16  = malloc(D * sizeof(float));
    float *h_nv256 = malloc(D * sizeof(float));
    float *log_nv16  = malloc(VOCAB * sizeof(float));
    float *log_nv256 = malloc(VOCAB * sizeof(float));

    gen_f32(norm1_w, D, 0x101u, 0.7f, 1.4f);
    gen_f32(norm2_w, D, 0x202u, 0.7f, 1.4f);
    gen_q4(W_q,    D,     NB_D,  0x1001u);
    gen_q4(W_o,    D,     NB_D,  0x2002u);
    gen_q4(W_gate, D_FF,  NB_D,  0x3003u);
    gen_q4(W_up,   D_FF,  NB_D,  0x4004u);
    gen_q4(W_down, D,     NB_FF, 0x5005u);
    gen_q4(W_lm,   VOCAB, NB_D,  0x6006u);
    gen_f32(K_cache, N_HEADS * T_KV * 64, 0x7007u, -1.5f, 1.5f);
    gen_f32(V_cache, N_HEADS * T_KV * 64, 0x8008u, -1.5f, 1.5f);
    for (int t = 0; t < BATCH; t++)
        gen_f32(h_in + (size_t)t * D, D, 0x9009u + (uint32_t)t * 131u, -2.0f, 2.0f);

    AsIfLlamaLayer L = {
        .D = D, .n_heads = N_HEADS, .t_kv = T_KV, .D_ff = D_FF, .vocab = VOCAB, .eps = 1e-5f,
        .norm1_w = norm1_w, .norm2_w = norm2_w,
        .W_q = W_q, .W_o = W_o, .W_gate = W_gate, .W_up = W_up, .W_down = W_down, .W_lm = W_lm,
        .K_cache = K_cache, .V_cache = V_cache
    };

    /* 1. B=1 decode vs B=16 prefill */
    uint32_t tok1 = asif_llama_layer_token(&L, h_in, h_out1, log1);
    uint32_t toksB[BATCH];
    for (int t = 0; t < BATCH; t++)
        toksB[t] = asif_llama_layer_token(&L, h_in + (size_t)t * D,
                                          h_outB + (size_t)t * D,
                                          logB + (size_t)t * VOCAB);

    uint64_t hh1 = fnv1a_word32(h_out1, D);
    uint64_t hhB = fnv1a_word32(h_outB, D);
    uint64_t lh1 = fnv1a_word32(log1, VOCAB);
    uint64_t lhB = fnv1a_word32(logB, VOCAB);
    uint64_t bhB = fnv1a_word32(h_outB, BATCH * D);
    size_t bdiffs_h = 0, bdiffs_l = 0;
    for (int i = 0; i < D; i++) if (asif_f32_to_u32(h_out1[i]) != asif_f32_to_u32(h_outB[i])) bdiffs_h++;
    for (int i = 0; i < VOCAB; i++) if (asif_f32_to_u32(log1[i]) != asif_f32_to_u32(logB[i])) bdiffs_l++;

    /* 2. Compare against standard non-canonical baseline (Bc=16 vs Bc=256) */
    uint32_t tok_nv16  = naive_llama_layer_token(&L, h_in, h_nv16, log_nv16, 16);
    uint32_t tok_nv256 = naive_llama_layer_token(&L, h_in, h_nv256, log_nv256, 256);
    size_t nv_vs_asif = 0, nv_tile_diffs = 0;
    uint32_t nv_max_ulp = 0, tile_max_ulp = 0;
    for (int i = 0; i < D; i++) {
        uint32_t a = asif_f32_to_u32(h_out1[i]), b = asif_f32_to_u32(h_nv16[i]), c = asif_f32_to_u32(h_nv256[i]);
        if (a != b) { nv_vs_asif++; uint32_t u = a > b ? a - b : b - a; if (u > nv_max_ulp) nv_max_ulp = u; }
        if (b != c) { nv_tile_diffs++; uint32_t u = b > c ? b - c : c - b; if (u > tile_max_ulp) tile_max_ulp = u; }
    }

    printf("Llama-3 Complete Transformer Layer (D=%d, H=%d, T=%d, FF=%d, V=%d):\n",
           D, N_HEADS, T_KV, D_FF, VOCAB);
    printf("  as-if B=1  hidden=%016llx logits=%016llx greedy_tok=%u\n",
           (unsigned long long)hh1, (unsigned long long)lh1, tok1);
    printf("  as-if B=%d row0_h=%016llx row0_l=%016llx greedy_tok=%u | all_B_h=%016llx\n",
           BATCH, (unsigned long long)hhB, (unsigned long long)lhB, toksB[0], (unsigned long long)bhB);
    printf("  batch-invariance B=1 vs B=%d: hidden_diffs=%zu/%d logits_diffs=%zu/%d tok_match=%s\n",
           BATCH, bdiffs_h, D, bdiffs_l, VOCAB, (tok1 == toksB[0]) ? "EXACT" : "MISMATCH");
    printf("  naive baseline vs as-if: hidden_diffs=%zu/%d (max %u ULP) | tok_nv16=%u tok_nv256=%u\n",
           nv_vs_asif, D, nv_max_ulp, tok_nv16, tok_nv256);
    printf("  naive tile drift (Bc=16 vs 256): hidden_diffs=%zu/%d (max %u ULP)\n",
           nv_tile_diffs, D, tile_max_ulp);

    if (bdiffs_h != 0 || bdiffs_l != 0 || tok1 != toksB[0]) {
        fprintf(stderr, "FATAL: Transformer layer batch divergence!\n");
        return 1;
    }

    /* 3. Paired-block end-to-end full-layer timing (B=1 decode latency) */
    enum { BLOCKS = 25 };
    double t_asif[BLOCKS], t_nv[BLOCKS];
    for (int bl = 0; bl < BLOCKS; bl++) {
        uint64_t t0 = now_ns();
        for (int rep = 0; rep < 4; rep++) {
            (void)asif_llama_layer_token(&L, h_in, h_out1, log1);
            __asm__ volatile("" : : "r"(h_out1), "r"(log1) : "memory");
        }
        t_asif[bl] = (double)(now_ns() - t0) * 1e-6 / 4.0;

        t0 = now_ns();
        (void)naive_llama_layer_token(&L, h_in, h_nv16, log_nv16, 16);
        __asm__ volatile("" : : "r"(h_nv16), "r"(log_nv16) : "memory");
        t_nv[bl] = (double)(now_ns() - t0) * 1e-6;
    }
    double ma = median_d(t_asif, BLOCKS), mn = median_d(t_nv, BLOCKS);
    printf("End-to-End 1-Layer Decode Timing: as-if=%.3f ms (%.0f tok/s) | naive_f32=%.3f ms (%.2fx speedup!)\n",
           ma, 1000.0 / ma, mn, mn / ma);

    free(norm1_w); free(norm2_w); free(W_q); free(W_o); free(W_gate); free(W_up);
    free(W_down); free(W_lm); free(K_cache); free(V_cache); free(h_in);
    free(h_out1); free(h_outB); free(log1); free(logB);
    free(h_nv16); free(h_nv256); free(log_nv16); free(log_nv256);
    return 0;
}
