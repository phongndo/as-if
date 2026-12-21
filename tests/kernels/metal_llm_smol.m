/* Sequential SmolLM2 Q4_0 check. The host supplies token embeddings,
 * handles greedy selection and checks the last logit and cache hashes.
 * Append --trace PATH to keep every choice for tests/inference/replay.py. */
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include "../../kernels/x86_64/llm_smol.h"
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include "../inference/words.h"

#pragma STDC FP_CONTRACT OFF

static uint64_t fnv1a_f32(const float *a, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)asif_f32_to_u32(a[i]);
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t fnv1a_u32(const uint32_t *a, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)a[i];
        h *= 1099511628211ULL;
    }
    return h;
}

typedef struct { uint32_t batch, n_blocks; float inv_d, eps; } RmsParams;
typedef struct { uint32_t total_blocks; } QuantParams;
typedef struct { uint32_t M, NB, batch, pad; } QLinearParams;
typedef struct { uint32_t n; } ElemParams;
typedef struct { uint32_t n_heads, max_t, pos, pad; } RopeKvParams;
typedef struct { uint32_t n_heads, max_t, cur_len, pad; } CausalAttnParams;

static size_t align256(size_t x) { return (x + 255u) & ~(size_t)255u; }

typedef struct { size_t sc_off, qs_off; } Q4Off;

static Q4Off pack_q4(const AsIfQ4Block *W, size_t n_blocks,
                     uint8_t *sc_base, size_t *sc_cur,
                     uint8_t *qs_base, size_t *qs_cur) {
    Q4Off o = { *sc_cur, *qs_cur };
    float *sc_dst = (float *)(sc_base + o.sc_off);
    uint8_t *qs_dst = qs_base + o.qs_off;
    for (size_t b = 0; b < n_blocks; b++) {
        sc_dst[b] = W[b].scale;
        memcpy(qs_dst + b * 16u, W[b].qs, 16);
    }
    *sc_cur = align256(*sc_cur + n_blocks * 4u);
    *qs_cur = align256(*qs_cur + n_blocks * 16u);
    return o;
}

typedef struct {
    size_t attn_norm_off, ffn_norm_off;
    Q4Off wq, wk, wv, wo, wgate, wup, wdown;
} LayerOff;

static id<MTLComputePipelineState> make_pso(id<MTLDevice> dev, id<MTLLibrary> lib, const char *name) {
    NSError *err = nil;
    id<MTLFunction> fn = [lib newFunctionWithName:[NSString stringWithUTF8String:name]];
    if (!fn) { fprintf(stderr, "Missing Metal kernel: %s\n", name); exit(1); }
    id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
    if (!pso) { fprintf(stderr, "PSO error %s: %s\n", name, [[err localizedDescription] UTF8String]); exit(1); }
    return pso;
}

int main(int argc, char **argv) {
    @autoreleasepool {
        const char *model_path = (argc > 1) ? argv[1] : ".local/refs/smol-q4_0.gguf";
        const char *metal_path = (argc > 2) ? argv[2] : "kernels/metal/asif_transformer.metal";
        if (argc > 3 && (argc != 5 || strcmp(argv[3], "--trace"))) return 2;
        const char *trace = argc == 5 ? argv[4] : NULL;
        AsIfSmolModel M;
        if (asif_smol_load_gguf(model_path, &M) != 0) {
            fprintf(stderr, "FATAL: failed to load GGUF model: %s\n", model_path);
            return 1;
        }

        if (M.n_layers != 30 || M.D != 576 || M.D_ff != 1536 || M.vocab != 49152 ||
            M.n_heads != 9 || M.n_heads_kv != 3 || M.d_head != 64) {
            asif_smol_free(&M);
            return 2;
        }
        static const uint32_t prompt[41] = {
            788, 6530, 28, 253, 9552, 1230, 314, 253, 1782, 1230, 2852, 670, 216, 33,
            338, 553, 787, 2731, 3044, 40520, 550, 670, 216, 33, 284, 2581, 30, 330,
            1782, 1230, 2852, 670, 216, 33, 338, 314, 441, 9552, 314, 1217, 253
        };
        enum { N_PROMPT = 41, N_GEN = 24, MAX_T = 65 };
        const uint64_t kZen5TokH    = 0xe15766f19965d16cULL;
        const uint64_t kZen5LogitsH = 0xb223fa284b4b0fffULL;
        const uint64_t kZen5K30H    = 0x8f4eefb3a9d1e2d8ULL;
        const uint64_t kZen5V30H    = 0x3b92702d7be0bdadULL;

        const uint32_t NL = M.n_layers, D = M.D, D_FF = M.D_ff;
        const uint32_t NB_D = D / 32u, NB_FF = D_FF / 32u;
        const uint32_t KV_DIM = M.n_heads_kv * M.d_head;

        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) { fprintf(stderr, "No Metal device\n"); return 1; }
        id<MTLCommandQueue> queue = [dev newCommandQueue];

        NSError *err = nil;
        NSString *src = [NSString stringWithContentsOfFile:[NSString stringWithUTF8String:metal_path]
                                                  encoding:NSUTF8StringEncoding error:&err];
        if (!src) { fprintf(stderr, "Failed to read %s\n", metal_path); return 1; }
        MTLCompileOptions *opts = [MTLCompileOptions new];
        opts.mathMode = MTLMathModeSafe;
        id<MTLLibrary> lib = [dev newLibraryWithSource:src options:opts error:&err];
        if (!lib) { fprintf(stderr, "Metal compile error: %s\n", [[err localizedDescription] UTF8String]); return 1; }

        id<MTLComputePipelineState> p_rms  = make_pso(dev, lib, "layer_rmsnorm32_kernel");
        id<MTLComputePipelineState> p_qnt  = make_pso(dev, lib, "layer_e8m0_quant_kernel");
        id<MTLComputePipelineState> p_lin  = make_pso(dev, lib, "layer_q4_q8_linear_kernel");
        id<MTLComputePipelineState> p_rope = make_pso(dev, lib, "layer_rope_kv_append_kernel");
        id<MTLComputePipelineState> p_attn = make_pso(dev, lib, "layer_mha_pow2_causal_kernel");
        id<MTLComputePipelineState> p_swig = make_pso(dev, lib, "layer_swiglu_kernel");
        id<MTLComputePipelineState> p_add  = make_pso(dev, lib, "layer_vec_add_kernel");

        size_t per_layer_blocks = (size_t)D * NB_D * 3u + (size_t)KV_DIM * NB_D * 2u
                                + (size_t)D_FF * NB_D * 2u + (size_t)D * NB_FF;
        size_t lm_blocks = (size_t)M.vocab * NB_D;
        size_t total_blocks = (size_t)NL * per_layer_blocks + lm_blocks;
        size_t sc_cap = total_blocks * 4u + (NL * 10u + 4u) * 256u;
        size_t qs_cap = total_blocks * 16u + (NL * 10u + 4u) * 256u;
        size_t norm_stride = align256((size_t)D * 4u);
        size_t norm_cap = (size_t)(2u * NL + 1u) * norm_stride;

        MTLResourceOptions shared = MTLResourceStorageModeShared;
        id<MTLBuffer> b_wsc  = [dev newBufferWithLength:sc_cap options:shared];
        id<MTLBuffer> b_wqs  = [dev newBufferWithLength:qs_cap options:shared];
        id<MTLBuffer> b_norm = [dev newBufferWithLength:norm_cap options:shared];

        LayerOff *loff = (LayerOff *)calloc(NL, sizeof(LayerOff));
        size_t sc_cur = 0, qs_cur = 0, norm_cur = 0;
        for (uint32_t l = 0; l < NL; l++) {
            const AsIfSmolLayer *L = &M.layers[l];
            loff[l].attn_norm_off = norm_cur;
            memcpy((uint8_t *)b_norm.contents + norm_cur, L->attn_norm, D * 4u);
            norm_cur += norm_stride;
            loff[l].ffn_norm_off = norm_cur;
            memcpy((uint8_t *)b_norm.contents + norm_cur, L->ffn_norm, D * 4u);
            norm_cur += norm_stride;

            loff[l].wq    = pack_q4(L->W_q,    (size_t)D * NB_D,      (uint8_t *)b_wsc.contents, &sc_cur, (uint8_t *)b_wqs.contents, &qs_cur);
            loff[l].wk    = pack_q4(L->W_k,    (size_t)KV_DIM * NB_D, (uint8_t *)b_wsc.contents, &sc_cur, (uint8_t *)b_wqs.contents, &qs_cur);
            loff[l].wv    = pack_q4(L->W_v,    (size_t)KV_DIM * NB_D, (uint8_t *)b_wsc.contents, &sc_cur, (uint8_t *)b_wqs.contents, &qs_cur);
            loff[l].wo    = pack_q4(L->W_o,    (size_t)D * NB_D,      (uint8_t *)b_wsc.contents, &sc_cur, (uint8_t *)b_wqs.contents, &qs_cur);
            loff[l].wgate = pack_q4(L->W_gate, (size_t)D_FF * NB_D,   (uint8_t *)b_wsc.contents, &sc_cur, (uint8_t *)b_wqs.contents, &qs_cur);
            loff[l].wup   = pack_q4(L->W_up,   (size_t)D_FF * NB_D,   (uint8_t *)b_wsc.contents, &sc_cur, (uint8_t *)b_wqs.contents, &qs_cur);
            loff[l].wdown = pack_q4(L->W_down, (size_t)D * NB_FF,     (uint8_t *)b_wsc.contents, &sc_cur, (uint8_t *)b_wqs.contents, &qs_cur);
        }
        size_t out_norm_off = norm_cur;
        memcpy((uint8_t *)b_norm.contents + out_norm_off, M.output_norm, D * 4u);
        Q4Off wlm = pack_q4(M.output_weight, lm_blocks, (uint8_t *)b_wsc.contents, &sc_cur, (uint8_t *)b_wqs.contents, &qs_cur);

        size_t kv_layer_bytes = (size_t)M.n_heads_kv * MAX_T * 64u * 4u;
        size_t kv_layer_stride = align256(kv_layer_bytes);
        id<MTLBuffer> b_Kc   = [dev newBufferWithLength:(size_t)NL * kv_layer_stride options:shared];
        id<MTLBuffer> b_Vc   = [dev newBufferWithLength:(size_t)NL * kv_layer_stride options:shared];
        memset(b_Kc.contents, 0, (size_t)NL * kv_layer_stride);
        memset(b_Vc.contents, 0, (size_t)NL * kv_layer_stride);

        id<MTLBuffer> b_h    = [dev newBufferWithLength:D * 4u options:shared];
        id<MTLBuffer> b_x1   = [dev newBufferWithLength:D * 4u options:shared];
        id<MTLBuffer> b_q    = [dev newBufferWithLength:D * 4u options:shared];
        id<MTLBuffer> b_k    = [dev newBufferWithLength:KV_DIM * 4u options:shared];
        id<MTLBuffer> b_v    = [dev newBufferWithLength:KV_DIM * 4u options:shared];
        id<MTLBuffer> b_attn = [dev newBufferWithLength:D * 4u options:shared];
        id<MTLBuffer> b_o    = [dev newBufferWithLength:D * 4u options:shared];
        id<MTLBuffer> b_hmid = [dev newBufferWithLength:D * 4u options:shared];
        id<MTLBuffer> b_gate = [dev newBufferWithLength:D_FF * 4u options:shared];
        id<MTLBuffer> b_up   = [dev newBufferWithLength:D_FF * 4u options:shared];
        id<MTLBuffer> b_ffn  = [dev newBufferWithLength:D_FF * 4u options:shared];
        id<MTLBuffer> b_log  = [dev newBufferWithLength:(size_t)M.vocab * 4u options:shared];
        id<MTLBuffer> b_qsc  = [dev newBufferWithLength:NB_FF * 4u options:shared];
        id<MTLBuffer> b_qqs  = [dev newBufferWithLength:D_FF options:shared];

        RmsParams p_rms_v     = { 1u, NB_D, 1.0f / (float)D, M.eps };
        QuantParams p_qd_v    = { NB_D };
        QuantParams p_qff_v   = { NB_FF };
        QLinearParams p_lq_v  = { D, NB_D, 1u, 0u };
        QLinearParams p_lkv_v = { KV_DIM, NB_D, 1u, 0u };
        QLinearParams p_lff_v = { D_FF, NB_D, 1u, 0u };
        QLinearParams p_ldn_v = { D, NB_FF, 1u, 0u };
        QLinearParams p_llm_v = { M.vocab, NB_D, 1u, 0u };
        ElemParams p_epd_v    = { D };
        ElemParams p_epf_v    = { D_FF };
        const uint32_t nh_pack = M.n_heads | (M.n_heads_kv << 16);

        void (^run_step)(uint32_t, uint32_t, int) = ^(uint32_t pos, uint32_t tok, int do_lm) {
            asif_smol_embed_token(&M, tok, (float *)b_h.contents);
            RopeKvParams p_rp_v     = { nh_pack, MAX_T, pos, M.rope_neg_step_bits };
            CausalAttnParams p_at_v = { M.n_heads, MAX_T, pos + 1u, M.n_heads_kv };

            id<MTLCommandBuffer> cb = [queue commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];

            for (uint32_t l = 0; l < NL; l++) {
                size_t kv_off = (size_t)l * kv_layer_stride;
                /* 1. Pre-Attn RMSNorm */
                [enc setComputePipelineState:p_rms];
                [enc setBuffer:b_h offset:0 atIndex:0];
                [enc setBuffer:b_norm offset:loff[l].attn_norm_off atIndex:1];
                [enc setBuffer:b_x1 offset:0 atIndex:2];
                [enc setBytes:&p_rms_v length:sizeof(p_rms_v) atIndex:3];
                [enc dispatchThreadgroups:MTLSizeMake(1, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

                /* 2. E8M0 Q8_0 Quant */
                [enc setComputePipelineState:p_qnt];
                [enc setBuffer:b_x1 offset:0 atIndex:0];
                [enc setBuffer:b_qsc offset:0 atIndex:1];
                [enc setBuffer:b_qqs offset:0 atIndex:2];
                [enc setBytes:&p_qd_v length:sizeof(p_qd_v) atIndex:3];
                [enc dispatchThreads:MTLSizeMake(NB_D, 1, 1) threadsPerThreadgroup:MTLSizeMake(NB_D, 1, 1)];

                /* 3. Q, K, V projections */
                [enc setComputePipelineState:p_lin];
                [enc setBuffer:b_wsc offset:loff[l].wq.sc_off atIndex:0];
                [enc setBuffer:b_wqs offset:loff[l].wq.qs_off atIndex:1];
                [enc setBuffer:b_qsc offset:0 atIndex:2];
                [enc setBuffer:b_qqs offset:0 atIndex:3];
                [enc setBuffer:b_q offset:0 atIndex:4];
                [enc setBytes:&p_lq_v length:sizeof(p_lq_v) atIndex:5];
                [enc dispatchThreads:MTLSizeMake(D, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];

                [enc setBuffer:b_wsc offset:loff[l].wk.sc_off atIndex:0];
                [enc setBuffer:b_wqs offset:loff[l].wk.qs_off atIndex:1];
                [enc setBuffer:b_k offset:0 atIndex:4];
                [enc setBytes:&p_lkv_v length:sizeof(p_lkv_v) atIndex:5];
                [enc dispatchThreads:MTLSizeMake(KV_DIM, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];

                [enc setBuffer:b_wsc offset:loff[l].wv.sc_off atIndex:0];
                [enc setBuffer:b_wqs offset:loff[l].wv.qs_off atIndex:1];
                [enc setBuffer:b_v offset:0 atIndex:4];
                [enc setBytes:&p_lkv_v length:sizeof(p_lkv_v) atIndex:5];
                [enc dispatchThreads:MTLSizeMake(KV_DIM, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];

                /* 4. RoPE + KV-cache append */
                [enc setComputePipelineState:p_rope];
                [enc setBuffer:b_q offset:0 atIndex:0];
                [enc setBuffer:b_k offset:0 atIndex:1];
                [enc setBuffer:b_v offset:0 atIndex:2];
                [enc setBuffer:b_Kc offset:kv_off atIndex:3];
                [enc setBuffer:b_Vc offset:kv_off atIndex:4];
                [enc setBytes:&p_rp_v length:sizeof(p_rp_v) atIndex:5];
                [enc dispatchThreadgroups:MTLSizeMake(M.n_heads, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

                /* 5. Causal GQA Power-of-Two Online FlashAttention */
                [enc setComputePipelineState:p_attn];
                [enc setBuffer:b_q offset:0 atIndex:0];
                [enc setBuffer:b_Kc offset:kv_off atIndex:1];
                [enc setBuffer:b_Vc offset:kv_off atIndex:2];
                [enc setBuffer:b_attn offset:0 atIndex:3];
                [enc setBytes:&p_at_v length:sizeof(p_at_v) atIndex:4];
                [enc dispatchThreadgroups:MTLSizeMake(M.n_heads, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];

                /* 6. E8M0 + O-proj + residual */
                [enc setComputePipelineState:p_qnt];
                [enc setBuffer:b_attn offset:0 atIndex:0];
                [enc setBuffer:b_qsc offset:0 atIndex:1];
                [enc setBuffer:b_qqs offset:0 atIndex:2];
                [enc setBytes:&p_qd_v length:sizeof(p_qd_v) atIndex:3];
                [enc dispatchThreads:MTLSizeMake(NB_D, 1, 1) threadsPerThreadgroup:MTLSizeMake(NB_D, 1, 1)];

                [enc setComputePipelineState:p_lin];
                [enc setBuffer:b_wsc offset:loff[l].wo.sc_off atIndex:0];
                [enc setBuffer:b_wqs offset:loff[l].wo.qs_off atIndex:1];
                [enc setBuffer:b_qsc offset:0 atIndex:2];
                [enc setBuffer:b_qqs offset:0 atIndex:3];
                [enc setBuffer:b_o offset:0 atIndex:4];
                [enc setBytes:&p_lq_v length:sizeof(p_lq_v) atIndex:5];
                [enc dispatchThreads:MTLSizeMake(D, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];

                [enc setComputePipelineState:p_add];
                [enc setBuffer:b_h offset:0 atIndex:0];
                [enc setBuffer:b_o offset:0 atIndex:1];
                [enc setBuffer:b_hmid offset:0 atIndex:2];
                [enc setBytes:&p_epd_v length:sizeof(p_epd_v) atIndex:3];
                [enc dispatchThreads:MTLSizeMake(D, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];

                /* 7. Post-Attn RMSNorm + E8M0 + Gate/Up + SwiGLU + E8M0 + Down + residual */
                [enc setComputePipelineState:p_rms];
                [enc setBuffer:b_hmid offset:0 atIndex:0];
                [enc setBuffer:b_norm offset:loff[l].ffn_norm_off atIndex:1];
                [enc setBuffer:b_x1 offset:0 atIndex:2];
                [enc setBytes:&p_rms_v length:sizeof(p_rms_v) atIndex:3];
                [enc dispatchThreadgroups:MTLSizeMake(1, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

                [enc setComputePipelineState:p_qnt];
                [enc setBuffer:b_x1 offset:0 atIndex:0];
                [enc setBuffer:b_qsc offset:0 atIndex:1];
                [enc setBuffer:b_qqs offset:0 atIndex:2];
                [enc setBytes:&p_qd_v length:sizeof(p_qd_v) atIndex:3];
                [enc dispatchThreads:MTLSizeMake(NB_D, 1, 1) threadsPerThreadgroup:MTLSizeMake(NB_D, 1, 1)];

                [enc setComputePipelineState:p_lin];
                [enc setBuffer:b_wsc offset:loff[l].wgate.sc_off atIndex:0];
                [enc setBuffer:b_wqs offset:loff[l].wgate.qs_off atIndex:1];
                [enc setBuffer:b_qsc offset:0 atIndex:2];
                [enc setBuffer:b_qqs offset:0 atIndex:3];
                [enc setBuffer:b_gate offset:0 atIndex:4];
                [enc setBytes:&p_lff_v length:sizeof(p_lff_v) atIndex:5];
                [enc dispatchThreads:MTLSizeMake(D_FF, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];

                [enc setBuffer:b_wsc offset:loff[l].wup.sc_off atIndex:0];
                [enc setBuffer:b_wqs offset:loff[l].wup.qs_off atIndex:1];
                [enc setBuffer:b_up offset:0 atIndex:4];
                [enc setBytes:&p_lff_v length:sizeof(p_lff_v) atIndex:5];
                [enc dispatchThreads:MTLSizeMake(D_FF, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];

                [enc setComputePipelineState:p_swig];
                [enc setBuffer:b_gate offset:0 atIndex:0];
                [enc setBuffer:b_up offset:0 atIndex:1];
                [enc setBuffer:b_ffn offset:0 atIndex:2];
                [enc setBytes:&p_epf_v length:sizeof(p_epf_v) atIndex:3];
                [enc dispatchThreads:MTLSizeMake(D_FF, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];

                [enc setComputePipelineState:p_qnt];
                [enc setBuffer:b_ffn offset:0 atIndex:0];
                [enc setBuffer:b_qsc offset:0 atIndex:1];
                [enc setBuffer:b_qqs offset:0 atIndex:2];
                [enc setBytes:&p_qff_v length:sizeof(p_qff_v) atIndex:3];
                [enc dispatchThreads:MTLSizeMake(NB_FF, 1, 1) threadsPerThreadgroup:MTLSizeMake(NB_FF, 1, 1)];

                [enc setComputePipelineState:p_lin];
                [enc setBuffer:b_wsc offset:loff[l].wdown.sc_off atIndex:0];
                [enc setBuffer:b_wqs offset:loff[l].wdown.qs_off atIndex:1];
                [enc setBuffer:b_qsc offset:0 atIndex:2];
                [enc setBuffer:b_qqs offset:0 atIndex:3];
                [enc setBuffer:b_o offset:0 atIndex:4];
                [enc setBytes:&p_ldn_v length:sizeof(p_ldn_v) atIndex:5];
                [enc dispatchThreads:MTLSizeMake(D, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];

                [enc setComputePipelineState:p_add];
                [enc setBuffer:b_hmid offset:0 atIndex:0];
                [enc setBuffer:b_o offset:0 atIndex:1];
                [enc setBuffer:b_h offset:0 atIndex:2];
                [enc setBytes:&p_epd_v length:sizeof(p_epd_v) atIndex:3];
                [enc dispatchThreads:MTLSizeMake(D, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];
            }

            if (do_lm) {
                [enc setComputePipelineState:p_rms];
                [enc setBuffer:b_h offset:0 atIndex:0];
                [enc setBuffer:b_norm offset:out_norm_off atIndex:1];
                [enc setBuffer:b_x1 offset:0 atIndex:2];
                [enc setBytes:&p_rms_v length:sizeof(p_rms_v) atIndex:3];
                [enc dispatchThreadgroups:MTLSizeMake(1, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

                [enc setComputePipelineState:p_qnt];
                [enc setBuffer:b_x1 offset:0 atIndex:0];
                [enc setBuffer:b_qsc offset:0 atIndex:1];
                [enc setBuffer:b_qqs offset:0 atIndex:2];
                [enc setBytes:&p_qd_v length:sizeof(p_qd_v) atIndex:3];
                [enc dispatchThreads:MTLSizeMake(NB_D, 1, 1) threadsPerThreadgroup:MTLSizeMake(NB_D, 1, 1)];

                [enc setComputePipelineState:p_lin];
                [enc setBuffer:b_wsc offset:wlm.sc_off atIndex:0];
                [enc setBuffer:b_wqs offset:wlm.qs_off atIndex:1];
                [enc setBuffer:b_qsc offset:0 atIndex:2];
                [enc setBuffer:b_qqs offset:0 atIndex:3];
                [enc setBuffer:b_log offset:0 atIndex:4];
                [enc setBytes:&p_llm_v length:sizeof(p_llm_v) atIndex:5];
                [enc dispatchThreads:MTLSizeMake(M.vocab, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];
            }
            [enc endEncoding];
            [cb commit];
            [cb waitUntilCompleted];
            if (cb.status != MTLCommandBufferStatusCompleted) {
                fprintf(stderr, "Metal execution failed at position %u\n", pos);
                exit(1);
            }
        };

        uint32_t gen[N_GEN];
        float *scores = trace ? smol_trace_start(N_GEN, M.vocab) : NULL;
        for (uint32_t p = 0; p < N_PROMPT; p++)
            run_step(p, prompt[p], (p == N_PROMPT - 1u) ? 1 : 0);
        gen[0] = asif_greedy_argmax((const float *)b_log.contents, M.vocab);
        if (scores) memcpy(scores, b_log.contents, M.vocab * sizeof(float));

        for (uint32_t g = 1; g < N_GEN; g++) {
            run_step(N_PROMPT + g - 1u, gen[g - 1u], 1);
            gen[g] = asif_greedy_argmax((const float *)b_log.contents, M.vocab);
            if (scores) memcpy(scores + (size_t)g*M.vocab, b_log.contents, M.vocab * sizeof(float));
        }

        if (trace) smol_trace_save(trace, gen, scores, N_GEN, M.vocab,
                                   b_Kc.contents, b_Vc.contents, NL,
                                   kv_layer_bytes, kv_layer_stride);
        size_t kv_layer_elems = (size_t)M.n_heads_kv * MAX_T * 64u;
        uint64_t hk = 14695981039346656037ULL, hv = 14695981039346656037ULL;
        for (uint32_t l = 0; l < NL; l++) {
            const float *kl = (const float *)((const uint8_t *)b_Kc.contents + (size_t)l * kv_layer_stride);
            const float *vl = (const float *)((const uint8_t *)b_Vc.contents + (size_t)l * kv_layer_stride);
            for (size_t i = 0; i < kv_layer_elems; i++) {
                hk ^= (uint64_t)asif_f32_to_u32(kl[i]); hk *= 1099511628211ULL;
                hv ^= (uint64_t)asif_f32_to_u32(vl[i]); hv *= 1099511628211ULL;
            }
        }
        uint64_t h_tok    = fnv1a_u32(gen, N_GEN);
        uint64_t h_logits = fnv1a_f32((const float *)b_log.contents, M.vocab);

        printf("Metal 30-Layer SmolLM2-135M [%s]:\n", [dev.name UTF8String]);
        printf("  decoded English: \"");
        for (int i = 0; i < N_GEN; i++) asif_print_gpt2_piece(M.vocab_tokens[gen[i]]);
        printf("\"\n");
        printf("  hashes: tok=%016llx logits=%016llx K30=%016llx V30=%016llx\n",
               (unsigned long long)h_tok, (unsigned long long)h_logits,
               (unsigned long long)hk, (unsigned long long)hv);

        int fail = (h_tok != kZen5TokH || h_logits != kZen5LogitsH || hk != kZen5K30H || hv != kZen5V30H);
        if (fail) {
            fprintf(stderr, "Metal hash mismatch\n");
            fprintf(stderr, "  expected: tok=%016llx logits=%016llx K30=%016llx V30=%016llx\n",
                    (unsigned long long)kZen5TokH, (unsigned long long)kZen5LogitsH,
                    (unsigned long long)kZen5K30H, (unsigned long long)kZen5V30H);
        } else {
            printf("PASS: Metal 30-Layer SmolLM2-135M [%s] matched four reference hashes\n",
                   [dev.name UTF8String]);
        }

        free(loff);
        asif_smol_free(&M);
        return fail ? 1 : 0;
    }
}
