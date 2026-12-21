/* CPU inference experiments for the pinned SmolLM2 Q4_0 conversion.
 * The fixed scratch buffers and model conventions below are specific to
 * the supported shape. See docs/inference-audit.md for tested schedules,
 * compiler requirements and limits of the device comparisons. */
#ifndef AS_IF_LLM_SMOL_H
#define AS_IF_LLM_SMOL_H

#include "llm_transformer.h"
#include "llm_quantgemm.h"
#include "llm_paged_attn.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#pragma STDC FP_CONTRACT OFF

/* Pure-bit IEEE-754 binary16 -> binary32 conversion (zero hardware F16C/FP16 dependency). */
static inline float asif_f16_to_f32(uint16_t h) {
    uint32_t sign = ((uint32_t)(h & 0x8000u)) << 16;
    uint32_t exp  = (h >> 10) & 0x1Fu;
    uint32_t mant = h & 0x03FFu;
    uint32_t out;
    if (exp == 0u) {
        if (mant == 0u) {
            out = sign;
        } else {
            int e = -14;
            while ((mant & 0x0400u) == 0u) { mant <<= 1; e--; }
            mant &= 0x03FFu;
            out = sign | ((uint32_t)(e + 127) << 23) | (mant << 13);
        }
    } else if (exp == 31u) {
        out = sign | 0x7F800000u | (mant << 13);
    } else {
        out = sign | ((exp + 112u) << 23) | (mant << 13);
    }
    return asif_u32_to_f32(out);
}

typedef struct {
    float *attn_norm;       /* [D] */
    float *ffn_norm;        /* [D] */
    AsIfQ4Block *W_q;       /* [D, D/32] */
    AsIfQ4Block *W_k;       /* [kv_dim, D/32] */
    AsIfQ4Block *W_v;       /* [kv_dim, D/32] */
    AsIfQ4Block *W_o;       /* [D, D/32] */
    AsIfQ4Block *W_gate;    /* [D_ff, D/32] */
    AsIfQ4Block *W_up;      /* [D_ff, D/32] */
    AsIfQ4Block *W_down;    /* [D, D_ff/32] */
    AsIfQ4Packed P_q, P_k, P_v, P_o, P_gate, P_up, P_down;
} AsIfSmolLayer;

typedef struct {
    uint32_t n_layers;
    uint32_t D;
    uint32_t D_ff;
    uint32_t n_heads;
    uint32_t n_heads_kv;
    uint32_t d_head;
    uint32_t vocab;
    float eps;
    float rope_freq_base;
    uint32_t rope_neg_step_bits; /* binary32(-log2(rope_freq_base) / 32) */

    float *output_norm;          /* [D] */
    AsIfQ4Block *token_embd;     /* [vocab, D/32] (tied LM-head when output.weight absent) */
    AsIfQ4Block *output_weight;  /* aliases token_embd when tied */
    AsIfQ4Packed P_output;       /* packed LM head */
    AsIfSmolLayer *layers;       /* [n_layers] */
    char **vocab_tokens;         /* [vocab] raw GPT-2 BPE strings (optional) */
} AsIfSmolModel;

/* ---- Minimal, strict GGUF v3 binary parser ---- */
static inline int asif_gguf_read(FILE *f, void *buf, size_t n) {
    return fread(buf, 1, n, f) == n ? 0 : -1;
}

static inline int asif_gguf_read_u32(FILE *f, uint32_t *v) {
    return asif_gguf_read(f, v, 4);
}

static inline int asif_gguf_read_u64(FILE *f, uint64_t *v) {
    return asif_gguf_read(f, v, 8);
}

static inline int asif_gguf_read_str(FILE *f, char **out_s) {
    uint64_t len = 0;
    if (asif_gguf_read_u64(f, &len) != 0 || len > (1u << 24)) return -1;
    char *s = (char *)malloc((size_t)len + 1u);
    if (!s) return -1;
    if (len > 0 && asif_gguf_read(f, s, (size_t)len) != 0) { free(s); return -1; }
    s[len] = '\0';
    *out_s = s;
    return 0;
}

static inline int asif_gguf_skip_val(FILE *f, uint32_t vtype) {
    switch (vtype) {
        case 0: case 1: case 7: return fseek(f, 1, SEEK_CUR);
        case 2: case 3: return fseek(f, 2, SEEK_CUR);
        case 4: case 5: case 6: return fseek(f, 4, SEEK_CUR);
        case 10: case 11: case 12: return fseek(f, 8, SEEK_CUR);
        case 8: {
            uint64_t len = 0;
            if (asif_gguf_read_u64(f, &len) != 0) return -1;
            return fseek(f, (long)len, SEEK_CUR);
        }
        case 9: {
            uint32_t et = 0; uint64_t cnt = 0;
            if (asif_gguf_read_u32(f, &et) != 0 || asif_gguf_read_u64(f, &cnt) != 0) return -1;
            for (uint64_t i = 0; i < cnt; i++)
                if (asif_gguf_skip_val(f, et) != 0) return -1;
            return 0;
        }
        default: return -1;
    }
}

typedef struct {
    char *name;
    uint64_t dims[4];
    uint32_t n_dims;
    uint32_t ttype;
    uint64_t offset;
} AsIfGgufTensorInfo;

static inline void asif_smol_free(AsIfSmolModel *M) {
    if (!M) return;
    free(M->output_norm);
    if (M->output_weight != M->token_embd) free(M->output_weight);
    free(M->token_embd);
    asif_q4_packed_free(&M->P_output);
    if (M->layers) {
        for (uint32_t l = 0; l < M->n_layers; l++) {
            free(M->layers[l].attn_norm);
            free(M->layers[l].ffn_norm);
            free(M->layers[l].W_q);
            free(M->layers[l].W_k);
            free(M->layers[l].W_v);
            free(M->layers[l].W_o);
            free(M->layers[l].W_gate);
            free(M->layers[l].W_up);
            free(M->layers[l].W_down);
            asif_q4_packed_free(&M->layers[l].P_q);
            asif_q4_packed_free(&M->layers[l].P_k);
            asif_q4_packed_free(&M->layers[l].P_v);
            asif_q4_packed_free(&M->layers[l].P_o);
            asif_q4_packed_free(&M->layers[l].P_gate);
            asif_q4_packed_free(&M->layers[l].P_up);
            asif_q4_packed_free(&M->layers[l].P_down);
        }
        free(M->layers);
    }
    if (M->vocab_tokens) {
        for (uint32_t i = 0; i < M->vocab; i++) free(M->vocab_tokens[i]);
        free(M->vocab_tokens);
    }
    memset(M, 0, sizeof(*M));
}

static inline AsIfQ4Block *asif_load_q4_tensor(FILE *f, uint64_t file_off, size_t n_blocks) {
    if (fseek(f, (long)file_off, SEEK_SET) != 0) return NULL;
    size_t raw_bytes = n_blocks * 18u;
    uint8_t *raw = (uint8_t *)malloc(raw_bytes);
    if (!raw) return NULL;
    if (fread(raw, 1, raw_bytes, f) != raw_bytes) { free(raw); return NULL; }
    AsIfQ4Block *dst = (AsIfQ4Block *)malloc(n_blocks * sizeof(AsIfQ4Block));
    if (!dst) { free(raw); return NULL; }
    for (size_t b = 0; b < n_blocks; b++) {
        uint16_t d16;
        memcpy(&d16, raw + b * 18u, 2);
        dst[b].scale = asif_f16_to_f32(d16);
        memcpy(dst[b].qs, raw + b * 18u + 2u, 16);
    }
    free(raw);
    return dst;
}

static inline float *asif_load_f32_tensor(FILE *f, uint64_t file_off, size_t n_elems) {
    if (fseek(f, (long)file_off, SEEK_SET) != 0) return NULL;
    float *dst = (float *)malloc(n_elems * sizeof(float));
    if (!dst) return NULL;
    if (fread(dst, sizeof(float), n_elems, f) != n_elems) { free(dst); return NULL; }
    return dst;
}

static inline int asif_smol_load_gguf(const char *path, AsIfSmolModel *M) {
    memset(M, 0, sizeof(*M));
    M->eps = 1e-5f;
    M->rope_freq_base = 100000.0f;
    M->d_head = 64u;

    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "asif_smol: failed to open %s\n", path); return -1; }

    char magic[4];
    uint32_t version = 0;
    uint64_t n_tensors = 0, n_kv = 0;
    if (asif_gguf_read(f, magic, 4) != 0 || memcmp(magic, "GGUF", 4) != 0 ||
        asif_gguf_read_u32(f, &version) != 0 || version < 2u ||
        asif_gguf_read_u64(f, &n_tensors) != 0 ||
        asif_gguf_read_u64(f, &n_kv) != 0) {
        fclose(f); return -1;
    }

    for (uint64_t i = 0; i < n_kv; i++) {
        char *key = NULL;
        uint32_t vtype = 0;
        if (asif_gguf_read_str(f, &key) != 0 || asif_gguf_read_u32(f, &vtype) != 0) {
            free(key); fclose(f); asif_smol_free(M); return -1;
        }
        int handled = 0;
        if (strcmp(key, "llama.block_count") == 0 && vtype == 4u) {
            if (asif_gguf_read_u32(f, &M->n_layers) != 0) goto fail_kv;
            handled = 1;
        } else if (strcmp(key, "llama.embedding_length") == 0 && vtype == 4u) {
            if (asif_gguf_read_u32(f, &M->D) != 0) goto fail_kv;
            handled = 1;
        } else if (strcmp(key, "llama.feed_forward_length") == 0 && vtype == 4u) {
            if (asif_gguf_read_u32(f, &M->D_ff) != 0) goto fail_kv;
            handled = 1;
        } else if (strcmp(key, "llama.attention.head_count") == 0 && vtype == 4u) {
            if (asif_gguf_read_u32(f, &M->n_heads) != 0) goto fail_kv;
            handled = 1;
        } else if (strcmp(key, "llama.attention.head_count_kv") == 0 && vtype == 4u) {
            if (asif_gguf_read_u32(f, &M->n_heads_kv) != 0) goto fail_kv;
            handled = 1;
        } else if (strcmp(key, "llama.vocab_size") == 0 && vtype == 4u) {
            if (asif_gguf_read_u32(f, &M->vocab) != 0) goto fail_kv;
            handled = 1;
        } else if (strcmp(key, "llama.rope.dimension_count") == 0 && vtype == 4u) {
            if (asif_gguf_read_u32(f, &M->d_head) != 0) goto fail_kv;
            handled = 1;
        } else if (strcmp(key, "llama.rope.freq_base") == 0 && vtype == 6u) {
            if (asif_gguf_read(f, &M->rope_freq_base, 4) != 0) goto fail_kv;
            handled = 1;
        } else if (strcmp(key, "llama.attention.layer_norm_rms_epsilon") == 0 && vtype == 6u) {
            if (asif_gguf_read(f, &M->eps, 4) != 0) goto fail_kv;
            handled = 1;
        } else if (strcmp(key, "tokenizer.ggml.tokens") == 0 && vtype == 9u) {
            uint32_t et = 0; uint64_t cnt = 0;
            if (asif_gguf_read_u32(f, &et) != 0 || asif_gguf_read_u64(f, &cnt) != 0 || et != 8u)
                goto fail_kv;
            M->vocab = (uint32_t)cnt;
            M->vocab_tokens = (char **)calloc((size_t)cnt, sizeof(char *));
            if (!M->vocab_tokens) goto fail_kv;
            for (uint64_t k = 0; k < cnt; k++) {
                if (asif_gguf_read_str(f, &M->vocab_tokens[k]) != 0) goto fail_kv;
            }
            handled = 1;
        }
        if (!handled && asif_gguf_skip_val(f, vtype) != 0) goto fail_kv;
        free(key);
        continue;
    fail_kv:
        free(key); fclose(f); asif_smol_free(M); return -1;
    }

    if (M->n_layers == 0 || M->D == 0 || M->D % 32u != 0 || M->D_ff % 32u != 0 ||
        M->d_head != 64u || M->n_heads == 0 || M->n_heads_kv == 0) {
        fclose(f); asif_smol_free(M); return -1;
    }
    /* Exact canonical neg_step bits for cross-silicon identical RoPE frequencies */
    if (M->rope_freq_base == 100000.0f)      M->rope_neg_step_bits = 0xbf04e08bu;
    else if (M->rope_freq_base == 10000.0f)  M->rope_neg_step_bits = 0xbed49a78u;
    else {
        float ns = (float)(-log2((double)M->rope_freq_base) / 32.0);
        M->rope_neg_step_bits = asif_f32_to_u32(ns);
    }

    AsIfGgufTensorInfo *tinfo = (AsIfGgufTensorInfo *)calloc((size_t)n_tensors, sizeof(*tinfo));
    if (!tinfo) { fclose(f); asif_smol_free(M); return -1; }
    for (uint64_t i = 0; i < n_tensors; i++) {
        if (asif_gguf_read_str(f, &tinfo[i].name) != 0 ||
            asif_gguf_read_u32(f, &tinfo[i].n_dims) != 0 || tinfo[i].n_dims > 4u) {
            for (uint64_t j = 0; j <= i; j++) free(tinfo[j].name);
            free(tinfo); fclose(f); asif_smol_free(M); return -1;
        }
        for (uint32_t d = 0; d < tinfo[i].n_dims; d++) {
            if (asif_gguf_read_u64(f, &tinfo[i].dims[d]) != 0) {
                for (uint64_t j = 0; j <= i; j++) free(tinfo[j].name);
                free(tinfo); fclose(f); asif_smol_free(M); return -1;
            }
        }
        if (asif_gguf_read_u32(f, &tinfo[i].ttype) != 0 ||
            asif_gguf_read_u64(f, &tinfo[i].offset) != 0) {
            for (uint64_t j = 0; j <= i; j++) free(tinfo[j].name);
            free(tinfo); fclose(f); asif_smol_free(M); return -1;
        }
    }
    long header_end = ftell(f);
    uint64_t data_off = ((uint64_t)header_end + 31u) & ~(uint64_t)31u;

    M->layers = (AsIfSmolLayer *)calloc(M->n_layers, sizeof(AsIfSmolLayer));
    if (!M->layers) {
        for (uint64_t j = 0; j < n_tensors; j++) free(tinfo[j].name);
        free(tinfo); fclose(f); asif_smol_free(M); return -1;
    }

    size_t nb_d  = M->D / 32u;
    size_t nb_ff = M->D_ff / 32u;
    size_t kv_dim = M->n_heads_kv * M->d_head;

    int err = 0;
    for (uint64_t i = 0; i < n_tensors && !err; i++) {
        const char *nm = tinfo[i].name;
        uint64_t off = data_off + tinfo[i].offset;
        if (strcmp(nm, "output_norm.weight") == 0) {
            M->output_norm = asif_load_f32_tensor(f, off, M->D);
            if (!M->output_norm) err = 1;
        } else if (strcmp(nm, "token_embd.weight") == 0) {
            M->token_embd = asif_load_q4_tensor(f, off, (size_t)M->vocab * nb_d);
            if (!M->token_embd) err = 1;
        } else if (strcmp(nm, "output.weight") == 0) {
            M->output_weight = asif_load_q4_tensor(f, off, (size_t)M->vocab * nb_d);
            if (!M->output_weight) err = 1;
        } else if (strncmp(nm, "blk.", 4) == 0) {
            unsigned l = 0;
            char suffix[64];
            if (sscanf(nm, "blk.%u.%63s", &l, suffix) == 2 && l < M->n_layers) {
                AsIfSmolLayer *L = &M->layers[l];
                if (strcmp(suffix, "attn_norm.weight") == 0)      L->attn_norm = asif_load_f32_tensor(f, off, M->D);
                else if (strcmp(suffix, "ffn_norm.weight") == 0)  L->ffn_norm  = asif_load_f32_tensor(f, off, M->D);
                else if (strcmp(suffix, "attn_q.weight") == 0)    L->W_q       = asif_load_q4_tensor(f, off, M->D * nb_d);
                else if (strcmp(suffix, "attn_k.weight") == 0)    L->W_k       = asif_load_q4_tensor(f, off, kv_dim * nb_d);
                else if (strcmp(suffix, "attn_v.weight") == 0)    L->W_v       = asif_load_q4_tensor(f, off, kv_dim * nb_d);
                else if (strcmp(suffix, "attn_output.weight") == 0) L->W_o     = asif_load_q4_tensor(f, off, M->D * nb_d);
                else if (strcmp(suffix, "ffn_gate.weight") == 0)  L->W_gate    = asif_load_q4_tensor(f, off, M->D_ff * nb_d);
                else if (strcmp(suffix, "ffn_up.weight") == 0)    L->W_up      = asif_load_q4_tensor(f, off, M->D_ff * nb_d);
                else if (strcmp(suffix, "ffn_down.weight") == 0)  L->W_down    = asif_load_q4_tensor(f, off, M->D * nb_ff);
            }
        }
    }

    for (uint64_t j = 0; j < n_tensors; j++) free(tinfo[j].name);
    free(tinfo);
    fclose(f);

    if (err || !M->output_norm || !M->token_embd) { asif_smol_free(M); return -1; }
    if (!M->output_weight) M->output_weight = M->token_embd;
    for (uint32_t l = 0; l < M->n_layers; l++) {
        AsIfSmolLayer *L = &M->layers[l];
        if (!L->attn_norm || !L->ffn_norm || !L->W_q || !L->W_k || !L->W_v ||
            !L->W_o || !L->W_gate || !L->W_up || !L->W_down) {
            asif_smol_free(M); return -1;
        }
        if (asif_q4_pack(L->W_q,    M->D,   nb_d,  &L->P_q) != 0 ||
            asif_q4_pack(L->W_k,    kv_dim, nb_d,  &L->P_k) != 0 ||
            asif_q4_pack(L->W_v,    kv_dim, nb_d,  &L->P_v) != 0 ||
            asif_q4_pack(L->W_o,    M->D,   nb_d,  &L->P_o) != 0 ||
            asif_q4_pack(L->W_gate, M->D_ff, nb_d, &L->P_gate) != 0 ||
            asif_q4_pack(L->W_up,   M->D_ff, nb_d, &L->P_up) != 0 ||
            asif_q4_pack(L->W_down, M->D,   nb_ff, &L->P_down) != 0) {
            asif_smol_free(M); return -1;
        }
    }
    if (asif_q4_pack(M->output_weight, M->vocab, nb_d, &M->P_output) != 0) {
        asif_smol_free(M); return -1;
    }
    return 0;
}

/* Exact cross-silicon Q4_0 token embedding dequantization: one IEEE-754 fmul per lane. */
static inline void asif_smol_embed_token(const AsIfSmolModel *M, uint32_t tok, float *restrict out) {
    size_t nb = M->D / 32u;
    const AsIfQ4Block *row = M->token_embd + (size_t)tok * nb;
    for (size_t b = 0; b < nb; b++) {
        float sc = row[b].scale;
        const uint8_t *qs = row[b].qs;
        for (int j = 0; j < 16; j++) {
            out[32u * b + (size_t)j]       = sc * (float)((int32_t)(qs[j] & 0x0Fu) - 8);
            out[32u * b + (size_t)j + 16u] = sc * (float)((int32_t)(qs[j] >> 4) - 8);
        }
    }
}

/* Bit-exact row-partitioned persistent thread pool for packed Q4_0 x Q8_0 GEMV/GEMM
 * and independent per-token prefill stages (0 bit diffs vs 1T B=1!). */
static inline void asif_cpu_pause(void) {
#if defined(__x86_64__)
    __asm__ volatile("pause" ::: "memory");
#elif defined(__aarch64__)
    __asm__ volatile("yield" ::: "memory");
#endif
}

typedef void (*AsIfRangeFn)(void *ctx, size_t i0, size_t i1);
typedef void (*AsIfStrideFn)(void *ctx, size_t tid, size_t nt);

typedef struct {
    int mode; /* 0 = single GEMM, 1 = range fn, 2 = multi-GEMM, 3 = strided fn */
    const AsIfQ4Block *W;
    const AsIfQ4Packed *P;
    const AsIfQ8Block *X;
    float *Y;
    size_t M, nb, B;
    /* Multi-GEMM up to 3 matrices sharing X & B */
    int n_mats;
    const AsIfQ4Block *Wm[3];
    const AsIfQ4Packed *Pm[3];
    float *Ym[3];
    size_t Mm[3];
    AsIfRangeFn fn;
    AsIfStrideFn sfn;
    void *ctx;
    size_t N;
} AsIfGemmJob;

typedef struct AsIfPool AsIfPool;

typedef struct {
    AsIfPool *pool;
    int tid;
} AsIfPoolArg;

struct AsIfPool {
    int n_threads;
    pthread_t threads[15];
    AsIfPoolArg args[15];
    _Alignas(64) _Atomic uint64_t gen;
    _Alignas(64) _Atomic int done_cnt;
    _Alignas(64) _Atomic int stop;
    _Alignas(64) AsIfGemmJob job;
};

static inline void asif_balanced_slice(size_t total, int tid, int nt, size_t *out0, size_t *out1) {
    size_t base = total / (size_t)nt;
    size_t rem  = total % (size_t)nt;
    size_t t    = (size_t)tid;
    size_t p0   = t * base + (t < rem ? t : rem);
    *out0 = p0;
    *out1 = p0 + base + (t < rem ? 1u : 0u);
}

static inline void asif_gemm_slice(const AsIfGemmJob *J, int tid, int nt) {
    if (J->mode == 3) {
        J->sfn(J->ctx, (size_t)tid, (size_t)nt);
        return;
    }
    if (J->mode == 1) {
        size_t i0, i1;
        asif_balanced_slice(J->N, tid, nt, &i0, &i1);
        if (i0 < i1) J->fn(J->ctx, i0, i1);
        return;
    }
    if (J->mode == 2) {
        size_t total_panels = 0;
        for (int k = 0; k < J->n_mats; k++) total_panels += (J->Mm[k] + 15u) >> 4;
        size_t p0, p1;
        asif_balanced_slice(total_panels, tid, nt, &p0, &p1);
        if (p0 >= p1) return;
        size_t cur = 0;
        for (int k = 0; k < J->n_mats; k++) {
            size_t np = (J->Mm[k] + 15u) >> 4;
            size_t lo = (p0 > cur) ? (p0 - cur) : 0u;
            size_t hi = (p1 < cur + np) ? (p1 - cur) : np;
            if (p0 < cur + np && p1 > cur && lo < hi) {
                size_t r0 = lo << 4;
                size_t r1 = hi << 4;
                if (r1 > J->Mm[k]) r1 = J->Mm[k];
                asif_q4_packed_gemm_range(J->Wm[k], J->Pm[k], J->X, J->Ym[k],
                                          J->Mm[k], J->nb, J->B, r0, r1);
            }
            cur += np;
        }
        return;
    }
    size_t M = J->M, nb = J->nb, B = J->B;
    size_t n_panels = (M + 15u) >> 4;
    size_t p0, p1;
    asif_balanced_slice(n_panels, tid, nt, &p0, &p1);
    if (p0 >= p1) return;
    size_t r0 = p0 << 4;
    size_t r1 = p1 << 4;
    if (r1 > M) r1 = M;
    asif_q4_packed_gemm_range(J->W, J->P, J->X, J->Y, M, nb, B, r0, r1);
}

static void *asif_pool_worker(void *arg) {
    AsIfPoolArg *A = (AsIfPoolArg *)arg;
    AsIfPool *P = A->pool;
    int tid = A->tid;
    uint64_t seen = 0;
    for (;;) {
        uint64_t g;
        while ((g = atomic_load_explicit(&P->gen, memory_order_acquire)) == seen) {
            if (atomic_load_explicit(&P->stop, memory_order_relaxed)) return NULL;
            asif_cpu_pause();
        }
        seen = g;
        asif_gemm_slice(&P->job, tid, P->n_threads);
        atomic_fetch_add_explicit(&P->done_cnt, 1, memory_order_release);
    }
}

/* The owner stops an idle pool, or the initialized prefix on startup
 * failure. Never release storage after an unconfirmed join. */
static inline int asif_pool_stop(AsIfPool *P, int started) {
    atomic_store_explicit(&P->stop, 1, memory_order_release);
    int err = 0;
    for (int t = 0; t < started; t++) {
        int rc = pthread_join(P->threads[t], NULL);
        if (!err) err = rc;
    }
    if (!err) free(P);
    return err;
}

/* A non-null result guarantees all requested participants, clamped to
 * 1..16. Dispatch with NULL explicitly selects the serial path. */
static inline AsIfPool *asif_pool_create(int n_threads) {
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 16) n_threads = 16;
    void *ptr = NULL;
    if (posix_memalign(&ptr, 64, sizeof(AsIfPool)) != 0) return NULL;
    AsIfPool *P = (AsIfPool *)ptr;
    memset(P, 0, sizeof(AsIfPool));
    P->n_threads = n_threads;
    atomic_init(&P->gen, 0);
    atomic_init(&P->done_cnt, 0);
    atomic_init(&P->stop, 0);
    for (int t = 1; t < n_threads; t++) {
        P->args[t - 1] = (AsIfPoolArg){P, t};
        if (pthread_create(&P->threads[t - 1], NULL, asif_pool_worker, &P->args[t - 1])) {
            asif_pool_stop(P, t - 1);
            return NULL;
        }
    }
    return P;
}

static inline int asif_pool_destroy(AsIfPool *P) {
    return P ? asif_pool_stop(P, P->n_threads - 1) : 0;
}

/* Single owner, synchronous jobs. No nested dispatch into the same pool. */
static inline void asif_pool_dispatch(AsIfPool *P, AsIfGemmJob J) {
    if (!P || P->n_threads <= 1) {
        asif_gemm_slice(&J, 0, 1);
        return;
    }
    P->job = J;
    atomic_store_explicit(&P->done_cnt, 0, memory_order_relaxed);
    atomic_fetch_add_explicit(&P->gen, 1, memory_order_release);
    asif_gemm_slice(&J, 0, P->n_threads);
    int need = P->n_threads - 1;
    while (atomic_load_explicit(&P->done_cnt, memory_order_acquire) < need) { asif_cpu_pause(); }
}

static inline void asif_q4_q8_gemm_pool(AsIfPool *P,
                                        const AsIfQ4Block *W, const AsIfQ4Packed *WP,
                                        const AsIfQ8Block *X,
                                        float *Y, size_t M, size_t nb, size_t B) {
    AsIfGemmJob J;
    memset(&J, 0, sizeof(J));
    J.mode = 0; J.W = W; J.P = WP; J.X = X; J.Y = Y; J.M = M; J.nb = nb; J.B = B;
    if (!P || P->n_threads <= 1 || M < 64u) {
        asif_gemm_slice(&J, 0, 1);
        return;
    }
    asif_pool_dispatch(P, J);
}

static inline void asif_q4_q8_gemm_multi(AsIfPool *P, int n_mats,
                                         const AsIfQ4Block *const *Wm,
                                         const AsIfQ4Packed *const *Pm,
                                         float *const *Ym, const size_t *Mm,
                                         const AsIfQ8Block *X, size_t nb, size_t B) {
    AsIfGemmJob J;
    memset(&J, 0, sizeof(J));
    J.mode = 2; J.n_mats = n_mats; J.X = X; J.nb = nb; J.B = B;
    for (int k = 0; k < n_mats; k++) {
        J.Wm[k] = Wm[k]; J.Pm[k] = Pm[k]; J.Ym[k] = Ym[k]; J.Mm[k] = Mm[k];
    }
    asif_pool_dispatch(P, J);
}

static inline void asif_pool_for(AsIfPool *P, size_t N, AsIfRangeFn fn, void *ctx) {
    AsIfGemmJob J;
    memset(&J, 0, sizeof(J));
    J.mode = 1; J.fn = fn; J.ctx = ctx; J.N = N;
    if (!P || P->n_threads <= 1 || N < 4u) {
        fn(ctx, 0, N);
        return;
    }
    asif_pool_dispatch(P, J);
}

static inline void asif_pool_strided(AsIfPool *P, AsIfStrideFn sfn, void *ctx) {
    AsIfGemmJob J;
    memset(&J, 0, sizeof(J));
    J.mode = 3; J.sfn = sfn; J.ctx = ctx;
    if (!P || P->n_threads <= 1) {
        sfn(ctx, 0, 1);
        return;
    }
    asif_pool_dispatch(P, J);
}

/* Only the last layer has no later layer reading its hidden states.
 * With pruning enabled, keep all K/V cache writes but run its query and
 * subsequent row operations only where the caller requests logits.
 * Compare cache words, scores and decisions, excluding FP status flags.
 * Keep the eager schedule for reference traces and intervention probes. */
#ifndef ASIF_SMOL_PRUNE_LAST
#define ASIF_SMOL_PRUNE_LAST 0
#endif
_Static_assert(ASIF_SMOL_PRUNE_LAST == 0 || ASIF_SMOL_PRUNE_LAST == 1,
               "ASIF_SMOL_PRUNE_LAST must be 0 or 1");

/* K and V cover [0,B). Q covers [first_q,B), possibly empty. */
static inline void asif_smol_qkv(AsIfPool *pool, const AsIfSmolLayer *L,
                                  const AsIfQ8Block *X, float *q, float *k, float *v,
                                  size_t D, size_t kv_dim, size_t B, size_t first_q) {
    const AsIfQ4Block *w[3]  = { L->W_q, L->W_k, L->W_v };
    const AsIfQ4Packed *p[3] = { &L->P_q, &L->P_k, &L->P_v };
    float *y[3]              = { q, k, v };
    size_t m[3]              = { D, kv_dim, kv_dim };
    size_t nb = D / 32u;
    if (!first_q) {
        asif_q4_q8_gemm_multi(pool, 3, w, p, y, m, X, nb, B);
    } else {
        asif_q4_q8_gemm_multi(pool, 2, w + 1, p + 1, y + 1, m + 1, X, nb, B);
        if (first_q < B)
            asif_q4_q8_gemm_pool(pool, L->W_q, &L->P_q, X + first_q * nb,
                                  q + first_q * D, D, nb, B - first_q);
    }
}

/* Single-token autoregressive forward step across all M->n_layers layers.
 * If logits_out != NULL, computes final norm + tied LM-head and returns greedy argmax. */
static inline uint32_t asif_smol_forward_token(const AsIfSmolModel *M,
                                               uint32_t pos,
                                               uint32_t tok,
                                               size_t max_t,
                                               float *K_cache,
                                               float *V_cache,
                                               float *logits_out,
                                               AsIfPool *pool) {
    const size_t D = M->D, D_ff = M->D_ff;
    const size_t nb_d = D / 32u, nb_ff = D_ff / 32u;
    const size_t kv_dim = M->n_heads_kv * M->d_head;
    const size_t kv_layer_stride = M->n_heads_kv * max_t * 64u;

    float h[1024], x1[1024], q[1024], k[512], v[512], attn[1024], o[1024], h_mid[1024];
    float gate[2048], up[2048], ffn[2048], down[1024];
    float rope_inv[32], rope_cos[32], rope_sin[32];
    AsIfQ8Block qd[32], qff[64];

    asif_rope_precompute_inv_freq(rope_inv, M->rope_neg_step_bits);
    asif_rope_precompute_pos(rope_cos, rope_sin, pos, rope_inv);
    asif_smol_embed_token(M, tok, h);

    for (uint32_t l = 0; l < M->n_layers; l++) {
        const AsIfSmolLayer *L = &M->layers[l];
        float *Kl = K_cache + (size_t)l * kv_layer_stride;
        float *Vl = V_cache + (size_t)l * kv_layer_stride;

        as_if_rmsnorm32_row(x1, h, L->attn_norm, D, M->eps);
        asif_e8m0_quantize_q8(x1, qd, nb_d);
        int cache_only = ASIF_SMOL_PRUNE_LAST && !logits_out && l + 1u == M->n_layers;
        asif_smol_qkv(pool, L, qd, q, k, v, D, kv_dim, 1, cache_only);

        if (!cache_only) asif_rope_apply_table(q, M->n_heads, rope_cos, rope_sin);
        asif_rope_apply_table(k, M->n_heads_kv, rope_cos, rope_sin);
        for (size_t kh = 0; kh < M->n_heads_kv; kh++) {
            memcpy(Kl + (kh * max_t + (size_t)pos) * 64u, k + kh * 64u, 64u * sizeof(float));
            memcpy(Vl + (kh * max_t + (size_t)pos) * 64u, v + kh * 64u, 64u * sizeof(float));
        }

        if (cache_only) break;
        asif_mha_pow2_causal_gqa(q, Kl, Vl, attn, M->n_heads, M->n_heads_kv, max_t, (size_t)pos + 1u);
        asif_e8m0_quantize_q8(attn, qd, nb_d);
        asif_q4_q8_gemm_pool(pool, L->W_o, &L->P_o, qd, o, D, nb_d, 1);
        asif_vec_add_f32(h, o, h_mid, D);

        as_if_rmsnorm32_row(x1, h_mid, L->ffn_norm, D, M->eps);
        asif_e8m0_quantize_q8(x1, qd, nb_d);
        {
            const AsIfQ4Block *w2[2]  = { L->W_gate, L->W_up };
            const AsIfQ4Packed *p2[2] = { &L->P_gate, &L->P_up };
            float *y2[2]              = { gate, up };
            size_t m2[2]              = { D_ff, D_ff };
            asif_q4_q8_gemm_multi(pool, 2, w2, p2, y2, m2, qd, nb_d, 1);
        }
        asif_swiglu_f32(gate, up, ffn, D_ff);
        asif_e8m0_quantize_q8(ffn, qff, nb_ff);
        asif_q4_q8_gemm_pool(pool, L->W_down, &L->P_down, qff, down, D, nb_ff, 1);
        asif_vec_add_f32(h_mid, down, h, D);
    }

    if (!logits_out) return 0u;
    as_if_rmsnorm32_row(x1, h, M->output_norm, D, M->eps);
    asif_e8m0_quantize_q8(x1, qd, nb_d);
    asif_q4_q8_gemm_pool(pool, M->output_weight, &M->P_output, qd, logits_out, M->vocab, nb_d, 1);
    return asif_greedy_argmax(logits_out, M->vocab);
}

/* Append at precisely the next live position of a sequence in P.
 * Requires a loaded model and a sequence built with that model.
 * Success returns 0. With a nonnull output, choose the next token from
 * the new logits separately. A failed append returns -1 without
 * advancing the prefix or writing scores. */
static inline int asif_smol_append_paged(const AsIfSmolModel *M,
                                         uint32_t pos, uint32_t tok,
                                         AsIfPagedKVPool *P, AsIfPagedSeq *S,
                                         float *logits_out, AsIfPool *pool) {
    if (S->cur_len != pos || tok >= M->vocab || !P->block_size || M->d_head != 64 ||
        M->n_layers != P->n_layers || M->n_heads_kv != P->n_heads_kv) return -1;
    const size_t D = M->D, D_ff = M->D_ff;
    const size_t nb_d = D / 32u, nb_ff = D_ff / 32u;
    const size_t kv_dim = M->n_heads_kv * M->d_head;

    if (asif_paged_ensure_writable_block(P, S, (size_t)pos / P->block_size) != 0)
        return -1;

    float h[1024], x1[1024], q[1024], k[512], v[512], attn[1024], o[1024], h_mid[1024];
    float gate[2048], up[2048], ffn[2048], down[1024];
    float rope_inv[32], rope_cos[32], rope_sin[32];
    AsIfQ8Block qd[32], qff[64];

    asif_rope_precompute_inv_freq(rope_inv, M->rope_neg_step_bits);
    asif_rope_precompute_pos(rope_cos, rope_sin, pos, rope_inv);
    asif_smol_embed_token(M, tok, h);

    for (uint32_t l = 0; l < M->n_layers; l++) {
        const AsIfSmolLayer *L = &M->layers[l];

        as_if_rmsnorm32_row(x1, h, L->attn_norm, D, M->eps);
        asif_e8m0_quantize_q8(x1, qd, nb_d);
        int cache_only = ASIF_SMOL_PRUNE_LAST && !logits_out && l + 1u == M->n_layers;
        asif_smol_qkv(pool, L, qd, q, k, v, D, kv_dim, 1, cache_only);

        if (!cache_only) asif_rope_apply_table(q, M->n_heads, rope_cos, rope_sin);
        asif_rope_apply_table(k, M->n_heads_kv, rope_cos, rope_sin);
        asif_paged_write_kv_layer(P, S, l, (size_t)pos, k, v);

        if (cache_only) break;
        asif_mha_pow2_paged_gqa(q, P, S, l, attn, M->n_heads, M->n_heads_kv, (size_t)pos + 1u);
        asif_e8m0_quantize_q8(attn, qd, nb_d);
        asif_q4_q8_gemm_pool(pool, L->W_o, &L->P_o, qd, o, D, nb_d, 1);
        asif_vec_add_f32(h, o, h_mid, D);

        as_if_rmsnorm32_row(x1, h_mid, L->ffn_norm, D, M->eps);
        asif_e8m0_quantize_q8(x1, qd, nb_d);
        {
            const AsIfQ4Block *w2[2]  = { L->W_gate, L->W_up };
            const AsIfQ4Packed *p2[2] = { &L->P_gate, &L->P_up };
            float *y2[2]              = { gate, up };
            size_t m2[2]              = { D_ff, D_ff };
            asif_q4_q8_gemm_multi(pool, 2, w2, p2, y2, m2, qd, nb_d, 1);
        }
        asif_swiglu_f32(gate, up, ffn, D_ff);
        asif_e8m0_quantize_q8(ffn, qff, nb_ff);
        asif_q4_q8_gemm_pool(pool, L->W_down, &L->P_down, qff, down, D, nb_ff, 1);
        asif_vec_add_f32(h_mid, down, h, D);
    }

    S->cur_len++;
    if (!logits_out) return 0;
    as_if_rmsnorm32_row(x1, h, M->output_norm, D, M->eps);
    asif_e8m0_quantize_q8(x1, qd, nb_d);
    asif_q4_q8_gemm_pool(pool, M->output_weight, &M->P_output, qd, logits_out, M->vocab, nb_d, 1);
    return 0;
}

typedef struct {
    const AsIfSmolModel *M;
    const AsIfSmolLayer *L;
    uint32_t pos0;
    size_t B;
    size_t max_t;
    float *H, *X1, *Q, *K, *V, *Attn, *O, *Gate, *Up, *Ffn, *Kl, *Vl;
    float *RopeCos, *RopeSin;
    AsIfQ8Block *Qd, *Qff;
    size_t first_q;
} AsIfPrefillCtx;

static void asif_pf_norm1(void *p, size_t b0, size_t b1) {
    AsIfPrefillCtx *C = (AsIfPrefillCtx *)p;
    size_t D = C->M->D, nb_d = D / 32u;
    for (size_t b = b0; b < b1; b++) {
        as_if_rmsnorm32_row(C->X1 + b * D, C->H + b * D, C->L->attn_norm, D, C->M->eps);
        asif_e8m0_quantize_q8(C->X1 + b * D, C->Qd + b * nb_d, nb_d);
    }
}
static void asif_pf_rope_kv(void *p, size_t b0, size_t b1) {
    AsIfPrefillCtx *C = (AsIfPrefillCtx *)p;
    size_t D = C->M->D, kv_dim = C->M->n_heads_kv * C->M->d_head;
    for (size_t b = b0; b < b1; b++) {
        uint32_t pos = C->pos0 + (uint32_t)b;
        const float *rc = C->RopeCos + b * 32u;
        const float *rs = C->RopeSin + b * 32u;
        if (!ASIF_SMOL_PRUNE_LAST || b >= C->first_q)
            asif_rope_apply_table(C->Q + b * D, C->M->n_heads, rc, rs);
        asif_rope_apply_table(C->K + b * kv_dim, C->M->n_heads_kv, rc, rs);
        for (size_t kh = 0; kh < C->M->n_heads_kv; kh++) {
            memcpy(C->Kl + (kh * C->max_t + (size_t)pos) * 64u, C->K + b * kv_dim + kh * 64u, 64u * sizeof(float));
            memcpy(C->Vl + (kh * C->max_t + (size_t)pos) * 64u, C->V + b * kv_dim + kh * 64u, 64u * sizeof(float));
        }
    }
}
static void asif_pf_mha_strided(void *p, size_t tid, size_t nt) {
    AsIfPrefillCtx *C = (AsIfPrefillCtx *)p;
    size_t D = C->M->D, nb_d = D / 32u;
    for (size_t b = tid; b < C->B; b += nt) {
        uint32_t pos = C->pos0 + (uint32_t)b;
        asif_mha_pow2_causal_gqa(C->Q + b * D, C->Kl, C->Vl, C->Attn + b * D,
                                 C->M->n_heads, C->M->n_heads_kv, C->max_t, (size_t)pos + 1u);
        asif_e8m0_quantize_q8(C->Attn + b * D, C->Qd + b * nb_d, nb_d);
    }
}
/* H is read and written through one pointer. H and O belong to
 * distinct scratch arrays, with disjoint rows assigned to each job. */
static inline void asif_pf_residual(float *restrict h, const float *restrict o, size_t d) {
    for (size_t i = 0; i < d; ++i) h[i] += o[i];
}

static void asif_pf_res_norm2(void *p, size_t b0, size_t b1) {
    AsIfPrefillCtx *C = (AsIfPrefillCtx *)p;
    size_t D = C->M->D, nb_d = D / 32u;
    for (size_t b = b0; b < b1; b++) {
        asif_pf_residual(C->H + b * D, C->O + b * D, D);
        as_if_rmsnorm32_row(C->X1 + b * D, C->H + b * D, C->L->ffn_norm, D, C->M->eps);
        asif_e8m0_quantize_q8(C->X1 + b * D, C->Qd + b * nb_d, nb_d);
    }
}
static void asif_pf_swiglu(void *p, size_t b0, size_t b1) {
    AsIfPrefillCtx *C = (AsIfPrefillCtx *)p;
    size_t D_ff = C->M->D_ff, nb_ff = D_ff / 32u;
    for (size_t b = b0; b < b1; b++) {
        asif_swiglu_f32(C->Gate + b * D_ff, C->Up + b * D_ff, C->Ffn + b * D_ff, D_ff);
        asif_e8m0_quantize_q8(C->Ffn + b * D_ff, C->Qff + b * nb_ff, nb_ff);
    }
}
static void asif_pf_res2(void *p, size_t b0, size_t b1) {
    AsIfPrefillCtx *C = (AsIfPrefillCtx *)p;
    size_t D = C->M->D;
    for (size_t b = b0; b < b1; b++)
        asif_pf_residual(C->H + b * D, C->O + b * D, D);
}
static void asif_pf_res2_norm1(void *p, size_t b0, size_t b1) {
    AsIfPrefillCtx *C = (AsIfPrefillCtx *)p;
    size_t D = C->M->D, nb_d = D / 32u;
    for (size_t b = b0; b < b1; b++) {
        asif_pf_residual(C->H + b * D, C->O + b * D, D);
        as_if_rmsnorm32_row(C->X1 + b * D, C->H + b * D, C->L->attn_norm, D, C->M->eps);
        asif_e8m0_quantize_q8(C->X1 + b * D, C->Qd + b * nb_d, nb_d);
    }
}

/* Batched prompt prefill of B tokens (B > 0) starting at pos0.
 * A null last_logits_out requests only cache updates and returns zero.
 * Otherwise return the greedy token for the final row. */
static inline uint32_t asif_smol_prefill_batch(const AsIfSmolModel *M,
                                               uint32_t pos0,
                                               const uint32_t *toks,
                                               size_t B,
                                               size_t max_t,
                                               float *K_cache,
                                               float *V_cache,
                                               float *last_logits_out,
                                               AsIfPool *pool) {
    const size_t D = M->D, D_ff = M->D_ff;
    const size_t nb_d = D / 32u, nb_ff = D_ff / 32u;
    const size_t kv_dim = M->n_heads_kv * M->d_head;
    const size_t kv_layer_stride = M->n_heads_kv * max_t * 64u;

    float *H    = (float *)malloc(B * D * sizeof(float));
    float *X1   = (float *)malloc(B * D * sizeof(float));
    float *Q    = (float *)malloc(B * D * sizeof(float));
    float *K    = (float *)malloc(B * kv_dim * sizeof(float));
    float *V    = (float *)malloc(B * kv_dim * sizeof(float));
    float *Attn = (float *)malloc(B * D * sizeof(float));
    float *O    = (float *)malloc(B * D * sizeof(float));
    float *Gate = (float *)malloc(B * D_ff * sizeof(float));
    float *Up   = (float *)malloc(B * D_ff * sizeof(float));
    float *Ffn  = (float *)malloc(B * D_ff * sizeof(float));
    float *RopeCos = (float *)malloc(B * 32u * sizeof(float));
    float *RopeSin = (float *)malloc(B * 32u * sizeof(float));
    AsIfQ8Block *Qd  = (AsIfQ8Block *)malloc(B * nb_d * sizeof(AsIfQ8Block));
    AsIfQ8Block *Qff = (AsIfQ8Block *)malloc(B * nb_ff * sizeof(AsIfQ8Block));

    float rope_inv[32];
    asif_rope_precompute_inv_freq(rope_inv, M->rope_neg_step_bits);
    for (size_t b = 0; b < B; b++) {
        asif_smol_embed_token(M, toks[b], H + b * D);
        asif_rope_precompute_pos(RopeCos + b * 32u, RopeSin + b * 32u, pos0 + (uint32_t)b, rope_inv);
    }

    AsIfPrefillCtx ctx = { M, &M->layers[0], pos0, B, max_t, H, X1, Q, K, V, Attn, O, Gate, Up, Ffn, NULL, NULL, RopeCos, RopeSin, Qd, Qff, 0 };
    asif_pool_for(pool, B, asif_pf_norm1, &ctx);

    for (uint32_t l = 0; l < M->n_layers; l++) {
        const AsIfSmolLayer *L = &M->layers[l];
        ctx.L  = L;
        ctx.Kl = K_cache + (size_t)l * kv_layer_stride;
        ctx.Vl = V_cache + (size_t)l * kv_layer_stride;

        size_t first_q = 0;
        if (ASIF_SMOL_PRUNE_LAST && l + 1u == M->n_layers)
            first_q = last_logits_out ? B - 1u : B;
        ctx.first_q = first_q;
        asif_smol_qkv(pool, L, Qd, Q, K, V, D, kv_dim, B, first_q);
        asif_pool_for(pool, B, asif_pf_rope_kv, &ctx);
        if (first_q) {
            if (!last_logits_out) break;
            /* The KV stores have joined. Keep the original absolute query
             * position and residual, and reuse row zero of all temporaries. */
            ctx.pos0 += (uint32_t)first_q;
            ctx.Q += first_q * D;
            ctx.H += first_q * D;
            ctx.B = 1;
        }
        asif_pool_strided(pool, asif_pf_mha_strided, &ctx);
        asif_q4_q8_gemm_pool(pool, L->W_o, &L->P_o, Qd, O, D, nb_d, ctx.B);
        asif_pool_for(pool, ctx.B, asif_pf_res_norm2, &ctx);
        {
            const AsIfQ4Block *w2[2]  = { L->W_gate, L->W_up };
            const AsIfQ4Packed *p2[2] = { &L->P_gate, &L->P_up };
            float *y2[2]              = { Gate, Up };
            size_t m2[2]              = { D_ff, D_ff };
            asif_q4_q8_gemm_multi(pool, 2, w2, p2, y2, m2, Qd, nb_d, ctx.B);
        }
        asif_pool_for(pool, ctx.B, asif_pf_swiglu, &ctx);
        asif_q4_q8_gemm_pool(pool, L->W_down, &L->P_down, Qff, O, D, nb_ff, ctx.B);
        if (l + 1u < M->n_layers) {
            ctx.L = &M->layers[l + 1u];
            asif_pool_for(pool, ctx.B, asif_pf_res2_norm1, &ctx);
        } else {
            asif_pool_for(pool, ctx.B, asif_pf_res2, &ctx);
        }
    }

    uint32_t next_tok = 0;
    if (last_logits_out) {
        as_if_rmsnorm32_row(X1, H + (B - 1u) * D, M->output_norm, D, M->eps);
        asif_e8m0_quantize_q8(X1, Qd, nb_d);
        asif_q4_q8_gemm_pool(pool, M->output_weight, &M->P_output, Qd, last_logits_out, M->vocab, nb_d, 1);
        next_tok = asif_greedy_argmax(last_logits_out, M->vocab);
    }

    free(H); free(X1); free(Q); free(K); free(V); free(Attn); free(O);
    free(Gate); free(Up); free(Ffn); free(RopeCos); free(RopeSin); free(Qd); free(Qff);
    return next_tok;
}

/* Decode GPT-2 byte-level BPE token piece to UTF-8 for readable stdout display. */
static inline void asif_print_gpt2_piece(const char *s) {
    if (!s) return;
    const unsigned char *p = (const unsigned char *)s;
    while (*p) {
        if (p[0] == 0xC4 && p[1] == 0xA0) { putchar(' ');  p += 2; } /* U+0120 Ġ -> space */
        else if (p[0] == 0xC4 && p[1] == 0x8A) { putchar('\n'); p += 2; } /* U+010A Ċ -> newline */
        else if (p[0] == 0xC4 && p[1] == 0x89) { putchar('\t'); p += 2; }
        else { putchar((int)*p); p++; }
    }
}

#endif
