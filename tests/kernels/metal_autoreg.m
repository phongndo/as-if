/* Apple Silicon Metal 4 GPU 32-Step Autoregressive Llama-3 Token Generation
 * with Bit-Exact RoPE & Live KV-Cache Append (`AsIf/Optimizations/RoPE.lean`).
 * Verifies 0 bit diffs in ALL 32 generated tokens, entire K_cache (16,384 f32s),
 * entire V_cache (16,384 f32s), and final hidden state (512 f32s) vs AMD Zen 5! */
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }

static uint64_t fnv1a_word32(const float *a, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)f2u(a[i]);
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

static void gen_q4_soa(float *sc, uint8_t *qs, size_t rows, size_t nb, uint32_t seed) {
    for (size_t r = 0; r < rows; r++) {
        for (size_t b = 0; b < nb; b++) {
            size_t idx = r * nb + b;
            uint32_t s = hash32((uint32_t)(idx * 2246822519u + seed));
            sc[idx] = 0.002f + ((float)(s & 0xFFFFu) / 65536.0f) * 0.012f;
            for (int j = 0; j < 16; j++) {
                uint32_t q = hash32((uint32_t)(idx * 37u + (uint32_t)j + seed * 17u));
                qs[idx * 16 + (size_t)j] = (uint8_t)(q & 0xFFu);
            }
        }
    }
}

static uint32_t greedy_argmax(const float *logits, size_t v) {
    uint32_t best = 0;
    float bv = logits[0];
    for (size_t i = 1; i < v; i++) if (logits[i] > bv) { bv = logits[i]; best = (uint32_t)i; }
    return best;
}

static void require(int ok, const char *msg) {
    if (!ok) { fprintf(stderr, "FAIL: %s\n", msg); exit(1); }
}

static id<MTLComputePipelineState> make_pso(id<MTLDevice> dev, id<MTLLibrary> lib, const char *name) {
    NSError *err = nil;
    id<MTLFunction> fn = [lib newFunctionWithName:[NSString stringWithUTF8String:name]];
    require(fn != nil, name);
    id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
    if (!pso) { fprintf(stderr, "FAIL pso %s: %s\n", name, [[err localizedDescription] UTF8String]); exit(1); }
    return pso;
}

typedef struct { uint32_t batch; uint32_t n_blocks; float inv_d; float eps; } RmsParams;
typedef struct { uint32_t total_blocks; } QuantParams;
typedef struct { uint32_t M; uint32_t NB; uint32_t batch; uint32_t pad; } QLinearParams;
typedef struct { uint32_t n_heads; uint32_t max_t; uint32_t pos; uint32_t pad; } RopeKvParams;
typedef struct { uint32_t n_heads; uint32_t max_t; uint32_t cur_len; uint32_t pad; } CausalAttnParams;
typedef struct { uint32_t n; } ElemParams;

typedef struct { id<MTLBuffer> sc; id<MTLBuffer> qs; } Q4Buf;
static Q4Buf make_q4_buf(id<MTLDevice> dev, size_t rows, size_t nb, uint32_t seed) {
    Q4Buf b;
    b.sc = [dev newBufferWithLength:rows * nb * 4 options:MTLResourceStorageModeShared];
    b.qs = [dev newBufferWithLength:rows * nb * 16 options:MTLResourceStorageModeShared];
    gen_q4_soa((float *)b.sc.contents, (uint8_t *)b.qs.contents, rows, nb, seed);
    return b;
}

int main(int argc, char **argv) {
    @autoreleasepool {
        require(argc >= 2, "Usage: test-metal-autoreg <asif_transformer.metal>");
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        require(dev != nil, "no Metal device");

        NSError *err = nil;
        NSString *src = [NSString stringWithContentsOfFile:[NSString stringWithUTF8String:argv[1]]
                                                  encoding:NSUTF8StringEncoding error:&err];
        require(src != nil, "cannot read metal source");
        MTLCompileOptions *opts = [MTLCompileOptions new];
        if (@available(macOS 15.0, *)) {
            opts.mathMode = MTLMathModeSafe;
            opts.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
        }
        id<MTLLibrary> lib = [dev newLibraryWithSource:src options:opts error:&err];
        if (!lib) { fprintf(stderr, "FAIL compile: %s\n", [[err localizedDescription] UTF8String]); return 1; }
        id<MTLCommandQueue> q = [dev newCommandQueue];

        id<MTLComputePipelineState> p_rms  = make_pso(dev, lib, "layer_rmsnorm32_kernel");
        id<MTLComputePipelineState> p_qnt  = make_pso(dev, lib, "layer_e8m0_quant_kernel");
        id<MTLComputePipelineState> p_lin  = make_pso(dev, lib, "layer_q4_q8_linear_kernel");
        id<MTLComputePipelineState> p_rope = make_pso(dev, lib, "layer_rope_kv_append_kernel");
        id<MTLComputePipelineState> p_attn = make_pso(dev, lib, "layer_mha_pow2_causal_kernel");
        id<MTLComputePipelineState> p_add  = make_pso(dev, lib, "layer_vec_add_kernel");
        id<MTLComputePipelineState> p_swig = make_pso(dev, lib, "layer_swiglu_kernel");

        enum { D = 512, N_HEADS = 8, MAX_T = 32, STEPS = 32, D_FF = 1024, VOCAB = 256 };
        enum { NB_D = D / 32, NB_FF = D_FF / 32 };
        const uint64_t kZen5TokH = 0x4050217ca0ebf835ULL;
        const uint64_t kZen5KH   = 0x6e41335a2ea4611cULL;
        const uint64_t kZen5VH   = 0x868c1ccd8f8dcd32ULL;
        const uint64_t kZen5HH   = 0x76f5bb48cd7f2dddULL;

        float *emb = malloc(VOCAB * D * sizeof(float));
        gen_f32(emb, VOCAB * D, 0xA00Au, -1.8f, 1.8f);
        id<MTLBuffer> b_n1 = [dev newBufferWithLength:D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_n2 = [dev newBufferWithLength:D * 4 options:MTLResourceStorageModeShared];
        gen_f32((float *)b_n1.contents, D, 0x101u, 0.7f, 1.4f);
        gen_f32((float *)b_n2.contents, D, 0x202u, 0.7f, 1.4f);

        Q4Buf W_q    = make_q4_buf(dev, D,     NB_D,  0x1001u);
        Q4Buf W_k    = make_q4_buf(dev, D,     NB_D,  0x1551u);
        Q4Buf W_v    = make_q4_buf(dev, D,     NB_D,  0x1AA1u);
        Q4Buf W_o    = make_q4_buf(dev, D,     NB_D,  0x2002u);
        Q4Buf W_gate = make_q4_buf(dev, D_FF,  NB_D,  0x3003u);
        Q4Buf W_up   = make_q4_buf(dev, D_FF,  NB_D,  0x4004u);
        Q4Buf W_down = make_q4_buf(dev, D,     NB_FF, 0x5005u);
        Q4Buf W_lm   = make_q4_buf(dev, VOCAB, NB_D,  0x6006u);

        id<MTLBuffer> b_Kcache = [dev newBufferWithLength:N_HEADS * MAX_T * 64 * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_Vcache = [dev newBufferWithLength:N_HEADS * MAX_T * 64 * 4 options:MTLResourceStorageModeShared];
        memset(b_Kcache.contents, 0, b_Kcache.length);
        memset(b_Vcache.contents, 0, b_Vcache.length);

        id<MTLBuffer> b_hin  = [dev newBufferWithLength:D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_x1   = [dev newBufferWithLength:D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_q    = [dev newBufferWithLength:D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_k    = [dev newBufferWithLength:D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_v    = [dev newBufferWithLength:D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_attn = [dev newBufferWithLength:D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_o    = [dev newBufferWithLength:D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_hmid = [dev newBufferWithLength:D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_x2   = [dev newBufferWithLength:D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_gate = [dev newBufferWithLength:D_FF * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_up   = [dev newBufferWithLength:D_FF * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_ffn  = [dev newBufferWithLength:D_FF * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_down = [dev newBufferWithLength:D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_hout = [dev newBufferWithLength:D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_log  = [dev newBufferWithLength:VOCAB * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_qsc  = [dev newBufferWithLength:NB_FF * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_qqs  = [dev newBufferWithLength:D_FF options:MTLResourceStorageModeShared];

        uint32_t seq[STEPS];
        uint32_t tok = 42u;
        double total_gpu_s = 0.0;

        for (uint32_t pos = 0; pos < STEPS; pos++) {
            memcpy(b_hin.contents, emb + (size_t)tok * D, D * sizeof(float));

            id<MTLCommandBuffer> cb = [q commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];

            RmsParams rp = { 1, NB_D, 1.0f / (float)D, 1e-5f };
            QuantParams qpd = { NB_D }, qpff = { NB_FF };
            QLinearParams lq = { D, NB_D, 1, 0 }, lff = { D_FF, NB_D, 1, 0 };
            QLinearParams ldn = { D, NB_FF, 1, 0 }, llm = { VOCAB, NB_D, 1, 0 };
            RopeKvParams rkp = { N_HEADS, MAX_T, pos, 0 };
            CausalAttnParams cap = { N_HEADS, MAX_T, pos + 1u, 0 };
            ElemParams epd = { D }, epff = { D_FF };

            /* 1. Pre-Attn RMSNorm -> E8M0 Quant -> Q, K, V */
            [enc setComputePipelineState:p_rms];
            [enc setBuffer:b_hin offset:0 atIndex:0]; [enc setBuffer:b_n1 offset:0 atIndex:1];
            [enc setBuffer:b_x1 offset:0 atIndex:2];  [enc setBytes:&rp length:sizeof(rp) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake(1, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            [enc setComputePipelineState:p_qnt];
            [enc setBuffer:b_x1 offset:0 atIndex:0]; [enc setBuffer:b_qsc offset:0 atIndex:1];
            [enc setBuffer:b_qqs offset:0 atIndex:2]; [enc setBytes:&qpd length:sizeof(qpd) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake(1, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            [enc setComputePipelineState:p_lin];
            [enc setBuffer:b_qsc offset:0 atIndex:2]; [enc setBuffer:b_qqs offset:0 atIndex:3];
            [enc setBytes:&lq length:sizeof(lq) atIndex:5];
            [enc setBuffer:W_q.sc offset:0 atIndex:0]; [enc setBuffer:W_q.qs offset:0 atIndex:1]; [enc setBuffer:b_q offset:0 atIndex:4];
            [enc dispatchThreadgroups:MTLSizeMake(D / 32, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];
            [enc setBuffer:W_k.sc offset:0 atIndex:0]; [enc setBuffer:W_k.qs offset:0 atIndex:1]; [enc setBuffer:b_k offset:0 atIndex:4];
            [enc dispatchThreadgroups:MTLSizeMake(D / 32, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];
            [enc setBuffer:W_v.sc offset:0 atIndex:0]; [enc setBuffer:W_v.qs offset:0 atIndex:1]; [enc setBuffer:b_v offset:0 atIndex:4];
            [enc dispatchThreadgroups:MTLSizeMake(D / 32, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            /* 2. Bit-Exact RoPE(pos) + Live KV-Cache Append -> Causal Power-of-Two Online FlashAttention */
            [enc setComputePipelineState:p_rope];
            [enc setBuffer:b_q offset:0 atIndex:0]; [enc setBuffer:b_k offset:0 atIndex:1];
            [enc setBuffer:b_v offset:0 atIndex:2]; [enc setBuffer:b_Kcache offset:0 atIndex:3];
            [enc setBuffer:b_Vcache offset:0 atIndex:4]; [enc setBytes:&rkp length:sizeof(rkp) atIndex:5];
            [enc dispatchThreadgroups:MTLSizeMake(N_HEADS, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            [enc setComputePipelineState:p_attn];
            [enc setBuffer:b_q offset:0 atIndex:0]; [enc setBuffer:b_Kcache offset:0 atIndex:1];
            [enc setBuffer:b_Vcache offset:0 atIndex:2]; [enc setBuffer:b_attn offset:0 atIndex:3];
            [enc setBytes:&cap length:sizeof(cap) atIndex:4];
            [enc dispatchThreadgroups:MTLSizeMake(N_HEADS, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];

            /* 3. O-proj + Residual -> Post-Attn RMSNorm -> Gate/Up/SwiGLU/Down + Residual -> LM Head */
            [enc setComputePipelineState:p_qnt];
            [enc setBuffer:b_attn offset:0 atIndex:0]; [enc setBuffer:b_qsc offset:0 atIndex:1];
            [enc setBuffer:b_qqs offset:0 atIndex:2];  [enc setBytes:&qpd length:sizeof(qpd) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake(1, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            [enc setComputePipelineState:p_lin];
            [enc setBuffer:W_o.sc offset:0 atIndex:0]; [enc setBuffer:W_o.qs offset:0 atIndex:1];
            [enc setBuffer:b_qsc offset:0 atIndex:2];  [enc setBuffer:b_qqs offset:0 atIndex:3];
            [enc setBuffer:b_o offset:0 atIndex:4];    [enc setBytes:&lq length:sizeof(lq) atIndex:5];
            [enc dispatchThreadgroups:MTLSizeMake(D / 32, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            [enc setComputePipelineState:p_add];
            [enc setBuffer:b_hin offset:0 atIndex:0]; [enc setBuffer:b_o offset:0 atIndex:1];
            [enc setBuffer:b_hmid offset:0 atIndex:2]; [enc setBytes:&epd length:sizeof(epd) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake(D / 64, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];

            [enc setComputePipelineState:p_rms];
            [enc setBuffer:b_hmid offset:0 atIndex:0]; [enc setBuffer:b_n2 offset:0 atIndex:1];
            [enc setBuffer:b_x2 offset:0 atIndex:2];   [enc setBytes:&rp length:sizeof(rp) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake(1, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            [enc setComputePipelineState:p_qnt];
            [enc setBuffer:b_x2 offset:0 atIndex:0];  [enc setBuffer:b_qsc offset:0 atIndex:1];
            [enc setBuffer:b_qqs offset:0 atIndex:2]; [enc setBytes:&qpd length:sizeof(qpd) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake(1, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            [enc setComputePipelineState:p_lin];
            [enc setBuffer:b_qsc offset:0 atIndex:2]; [enc setBuffer:b_qqs offset:0 atIndex:3];
            [enc setBytes:&lff length:sizeof(lff) atIndex:5];
            [enc setBuffer:W_gate.sc offset:0 atIndex:0]; [enc setBuffer:W_gate.qs offset:0 atIndex:1]; [enc setBuffer:b_gate offset:0 atIndex:4];
            [enc dispatchThreadgroups:MTLSizeMake(D_FF / 32, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];
            [enc setBuffer:W_up.sc offset:0 atIndex:0]; [enc setBuffer:W_up.qs offset:0 atIndex:1]; [enc setBuffer:b_up offset:0 atIndex:4];
            [enc dispatchThreadgroups:MTLSizeMake(D_FF / 32, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            [enc setComputePipelineState:p_swig];
            [enc setBuffer:b_gate offset:0 atIndex:0]; [enc setBuffer:b_up offset:0 atIndex:1];
            [enc setBuffer:b_ffn offset:0 atIndex:2];  [enc setBytes:&epff length:sizeof(epff) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake(D_FF / 64, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];

            [enc setComputePipelineState:p_qnt];
            [enc setBuffer:b_ffn offset:0 atIndex:0]; [enc setBuffer:b_qsc offset:0 atIndex:1];
            [enc setBuffer:b_qqs offset:0 atIndex:2]; [enc setBytes:&qpff length:sizeof(qpff) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake(1, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            [enc setComputePipelineState:p_lin];
            [enc setBuffer:W_down.sc offset:0 atIndex:0]; [enc setBuffer:W_down.qs offset:0 atIndex:1];
            [enc setBuffer:b_qsc offset:0 atIndex:2];     [enc setBuffer:b_qqs offset:0 atIndex:3];
            [enc setBuffer:b_down offset:0 atIndex:4];    [enc setBytes:&ldn length:sizeof(ldn) atIndex:5];
            [enc dispatchThreadgroups:MTLSizeMake(D / 32, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            [enc setComputePipelineState:p_add];
            [enc setBuffer:b_hmid offset:0 atIndex:0]; [enc setBuffer:b_down offset:0 atIndex:1];
            [enc setBuffer:b_hout offset:0 atIndex:2]; [enc setBytes:&epd length:sizeof(epd) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake(D / 64, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];

            [enc setComputePipelineState:p_qnt];
            [enc setBuffer:b_hout offset:0 atIndex:0]; [enc setBuffer:b_qsc offset:0 atIndex:1];
            [enc setBuffer:b_qqs offset:0 atIndex:2];  [enc setBytes:&qpd length:sizeof(qpd) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake(1, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            [enc setComputePipelineState:p_lin];
            [enc setBuffer:W_lm.sc offset:0 atIndex:0]; [enc setBuffer:W_lm.qs offset:0 atIndex:1];
            [enc setBuffer:b_qsc offset:0 atIndex:2];   [enc setBuffer:b_qqs offset:0 atIndex:3];
            [enc setBuffer:b_log offset:0 atIndex:4];   [enc setBytes:&llm length:sizeof(llm) atIndex:5];
            [enc dispatchThreadgroups:MTLSizeMake(VOCAB / 32, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            [enc endEncoding];
            [cb commit];
            [cb waitUntilCompleted];
            require(cb.status == MTLCommandBufferStatusCompleted, "Metal autoreg step failed");
            total_gpu_s += (double)(cb.GPUEndTime - cb.GPUStartTime);

            tok = greedy_argmax((const float *)b_log.contents, VOCAB);
            seq[pos] = tok;
        }

        uint64_t kh = fnv1a_word32((const float *)b_Kcache.contents, N_HEADS * MAX_T * 64);
        uint64_t vh = fnv1a_word32((const float *)b_Vcache.contents, N_HEADS * MAX_T * 64);
        uint64_t hh = fnv1a_word32((const float *)b_hout.contents, D);
        uint64_t th = 14695981039346656037ULL;
        for (int i = 0; i < STEPS; i++) { th ^= seq[i]; th *= 1099511628211ULL; }

        printf("[Metal 4 GPU] 32-Step Autoregressive Llama-3 + Bit-Exact RoPE + Live KV-Cache:\n");
        printf("  tokens[0..15]: ");
        for (int i = 0; i < 16; i++) printf("%u%s", seq[i], i == 15 ? "\n" : ",");
        printf("  Metal hashes: tok=%016llx K_cache=%016llx V_cache=%016llx final_h=%016llx\n",
               (unsigned long long)th, (unsigned long long)kh,
               (unsigned long long)vh, (unsigned long long)hh);
        printf("  Zen5  hashes: tok=%016llx K_cache=%016llx V_cache=%016llx final_h=%016llx\n",
               (unsigned long long)kZen5TokH, (unsigned long long)kZen5KH,
               (unsigned long long)kZen5VH, (unsigned long long)kZen5HH);
        require(th == kZen5TokH && kh == kZen5KH && vh == kZen5VH && hh == kZen5HH,
                "Metal 4 GPU 32-step autoregressive decode mismatch vs Zen 5!");
        printf("[PASS] Metal 4 GPU 32-Step Autoregressive Decode BIT-EXACT vs Zen 5 (0/33280 KV+hidden diffs, 32/32 tokens! GPU=%.2f ms, %.0f tok/s)\n",
               total_gpu_s * 1e3, (double)STEPS / total_gpu_s);
        free(emb);
    }
    return 0;
}
