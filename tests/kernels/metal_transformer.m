/* Apple Silicon Metal 4 GPU End-to-End Bit-Exact Llama-3 Transformer Layer Harness.
 * Executes ALL 8 stages (RMSNorm -> E8M0 Quant -> Q4xQ8 Q -> Online FlashAttn ->
 * O + Resid -> RMSNorm -> E8M0 Quant -> SwiGLU FFN + Resid -> LM Head -> Greedy Argmax)
 * in a SINGLE Metal command buffer and verifies 0 bit diffs against AMD Zen 5 AVX-512! */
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
typedef struct { uint32_t n_heads; uint32_t t_kv; uint32_t batch; uint32_t pad; } AttnParams;
typedef struct { uint32_t n; } ElemParams;

typedef struct { id<MTLBuffer> sc; id<MTLBuffer> qs; } Q4Buf;

static Q4Buf make_q4_buf(id<MTLDevice> dev, size_t rows, size_t nb, uint32_t seed) {
    Q4Buf b;
    b.sc = [dev newBufferWithLength:rows * nb * 4 options:MTLResourceStorageModeShared];
    b.qs = [dev newBufferWithLength:rows * nb * 16 options:MTLResourceStorageModeShared];
    gen_q4_soa((float *)b.sc.contents, (uint8_t *)b.qs.contents, rows, nb, seed);
    return b;
}

static int cmp_d(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}
static double median_d(double *v, int n) {
    qsort(v, (size_t)n, sizeof(double), cmp_d);
    return (n & 1) ? v[n / 2] : 0.5 * (v[n / 2 - 1] + v[n / 2]);
}

int main(int argc, char **argv) {
    @autoreleasepool {
        require(argc >= 2, "Usage: test-metal-transformer <asif_transformer.metal>");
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
        id<MTLComputePipelineState> p_attn = make_pso(dev, lib, "layer_mha_pow2_kernel");
        id<MTLComputePipelineState> p_add  = make_pso(dev, lib, "layer_vec_add_kernel");
        id<MTLComputePipelineState> p_swig = make_pso(dev, lib, "layer_swiglu_kernel");

        enum { D = 512, N_HEADS = 8, T_KV = 256, D_FF = 1024, VOCAB = 256, BATCH = 16 };
        enum { NB_D = D / 32, NB_FF = D_FF / 32 };
        const uint64_t kZen5Hidden  = 0x8c988058286cebd9ULL;
        const uint64_t kZen5Logits  = 0x85e17018a97439a4ULL;
        const uint64_t kZen5AllBH   = 0xf1b188410e6452baULL;
        const uint32_t kZen5Tok0    = 225u;

        id<MTLBuffer> b_n1 = [dev newBufferWithLength:D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_n2 = [dev newBufferWithLength:D * 4 options:MTLResourceStorageModeShared];
        gen_f32((float *)b_n1.contents, D, 0x101u, 0.7f, 1.4f);
        gen_f32((float *)b_n2.contents, D, 0x202u, 0.7f, 1.4f);

        Q4Buf W_q    = make_q4_buf(dev, D,     NB_D,  0x1001u);
        Q4Buf W_o    = make_q4_buf(dev, D,     NB_D,  0x2002u);
        Q4Buf W_gate = make_q4_buf(dev, D_FF,  NB_D,  0x3003u);
        Q4Buf W_up   = make_q4_buf(dev, D_FF,  NB_D,  0x4004u);
        Q4Buf W_down = make_q4_buf(dev, D,     NB_FF, 0x5005u);
        Q4Buf W_lm   = make_q4_buf(dev, VOCAB, NB_D,  0x6006u);

        id<MTLBuffer> b_K   = [dev newBufferWithLength:N_HEADS * T_KV * 64 * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_V   = [dev newBufferWithLength:N_HEADS * T_KV * 64 * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_hin = [dev newBufferWithLength:BATCH * D * 4 options:MTLResourceStorageModeShared];
        gen_f32((float *)b_K.contents, N_HEADS * T_KV * 64, 0x7007u, -1.5f, 1.5f);
        gen_f32((float *)b_V.contents, N_HEADS * T_KV * 64, 0x8008u, -1.5f, 1.5f);
        for (int t = 0; t < BATCH; t++)
            gen_f32((float *)b_hin.contents + (size_t)t * D, D, 0x9009u + (uint32_t)t * 131u, -2.0f, 2.0f);

        /* Scratch & output buffers */
        id<MTLBuffer> b_x1   = [dev newBufferWithLength:BATCH * D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_q    = [dev newBufferWithLength:BATCH * D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_attn = [dev newBufferWithLength:BATCH * D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_o    = [dev newBufferWithLength:BATCH * D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_hmid = [dev newBufferWithLength:BATCH * D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_x2   = [dev newBufferWithLength:BATCH * D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_gate = [dev newBufferWithLength:BATCH * D_FF * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_up   = [dev newBufferWithLength:BATCH * D_FF * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_ffn  = [dev newBufferWithLength:BATCH * D_FF * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_down = [dev newBufferWithLength:BATCH * D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_hout = [dev newBufferWithLength:BATCH * D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_log  = [dev newBufferWithLength:BATCH * VOCAB * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_qsc  = [dev newBufferWithLength:BATCH * NB_FF * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_qqs  = [dev newBufferWithLength:BATCH * D_FF options:MTLResourceStorageModeShared];

        /* Dispatch entire 1-layer Transformer + LM Head in ONE Metal command buffer! */
        double (^run_layer)(uint32_t) = ^double(uint32_t B) {
            id<MTLCommandBuffer> cb = [q commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];

            /* 1. Pre-Attn RMSNorm */
            RmsParams rp = { B, NB_D, 1.0f / (float)D, 1e-5f };
            [enc setComputePipelineState:p_rms];
            [enc setBuffer:b_hin offset:0 atIndex:0]; [enc setBuffer:b_n1 offset:0 atIndex:1];
            [enc setBuffer:b_x1 offset:0 atIndex:2];  [enc setBytes:&rp length:sizeof(rp) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake(B, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            /* 2. E8M0 Quant(x1) -> Q-proj */
            QuantParams qpd = { B * NB_D };
            [enc setComputePipelineState:p_qnt];
            [enc setBuffer:b_x1 offset:0 atIndex:0]; [enc setBuffer:b_qsc offset:0 atIndex:1];
            [enc setBuffer:b_qqs offset:0 atIndex:2]; [enc setBytes:&qpd length:sizeof(qpd) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake((qpd.total_blocks + 31) / 32, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            QLinearParams lq = { D, NB_D, B, 0 };
            [enc setComputePipelineState:p_lin];
            [enc setBuffer:W_q.sc offset:0 atIndex:0]; [enc setBuffer:W_q.qs offset:0 atIndex:1];
            [enc setBuffer:b_qsc offset:0 atIndex:2];  [enc setBuffer:b_qqs offset:0 atIndex:3];
            [enc setBuffer:b_q offset:0 atIndex:4];    [enc setBytes:&lq length:sizeof(lq) atIndex:5];
            [enc dispatchThreadgroups:MTLSizeMake(D / 32, B, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            /* 3. Multi-Head Power-of-Two Online FlashAttention */
            AttnParams ap = { N_HEADS, T_KV, B, 0 };
            [enc setComputePipelineState:p_attn];
            [enc setBuffer:b_q offset:0 atIndex:0]; [enc setBuffer:b_K offset:0 atIndex:1];
            [enc setBuffer:b_V offset:0 atIndex:2]; [enc setBuffer:b_attn offset:0 atIndex:3];
            [enc setBytes:&ap length:sizeof(ap) atIndex:4];
            [enc dispatchThreadgroups:MTLSizeMake(N_HEADS, B, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];

            /* 4. E8M0 Quant(attn) -> O-proj -> Residual Add */
            [enc setComputePipelineState:p_qnt];
            [enc setBuffer:b_attn offset:0 atIndex:0]; [enc setBuffer:b_qsc offset:0 atIndex:1];
            [enc setBuffer:b_qqs offset:0 atIndex:2];  [enc setBytes:&qpd length:sizeof(qpd) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake((qpd.total_blocks + 31) / 32, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            [enc setComputePipelineState:p_lin];
            [enc setBuffer:W_o.sc offset:0 atIndex:0]; [enc setBuffer:W_o.qs offset:0 atIndex:1];
            [enc setBuffer:b_qsc offset:0 atIndex:2];  [enc setBuffer:b_qqs offset:0 atIndex:3];
            [enc setBuffer:b_o offset:0 atIndex:4];    [enc setBytes:&lq length:sizeof(lq) atIndex:5];
            [enc dispatchThreadgroups:MTLSizeMake(D / 32, B, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            ElemParams epd = { B * D };
            [enc setComputePipelineState:p_add];
            [enc setBuffer:b_hin offset:0 atIndex:0]; [enc setBuffer:b_o offset:0 atIndex:1];
            [enc setBuffer:b_hmid offset:0 atIndex:2]; [enc setBytes:&epd length:sizeof(epd) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake((epd.n + 63) / 64, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];

            /* 5. Post-Attn RMSNorm -> E8M0 Quant(x2) -> Gate & Up -> SwiGLU */
            [enc setComputePipelineState:p_rms];
            [enc setBuffer:b_hmid offset:0 atIndex:0]; [enc setBuffer:b_n2 offset:0 atIndex:1];
            [enc setBuffer:b_x2 offset:0 atIndex:2];   [enc setBytes:&rp length:sizeof(rp) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake(B, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            [enc setComputePipelineState:p_qnt];
            [enc setBuffer:b_x2 offset:0 atIndex:0];  [enc setBuffer:b_qsc offset:0 atIndex:1];
            [enc setBuffer:b_qqs offset:0 atIndex:2]; [enc setBytes:&qpd length:sizeof(qpd) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake((qpd.total_blocks + 31) / 32, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            QLinearParams lff = { D_FF, NB_D, B, 0 };
            [enc setComputePipelineState:p_lin];
            [enc setBuffer:W_gate.sc offset:0 atIndex:0]; [enc setBuffer:W_gate.qs offset:0 atIndex:1];
            [enc setBuffer:b_qsc offset:0 atIndex:2];     [enc setBuffer:b_qqs offset:0 atIndex:3];
            [enc setBuffer:b_gate offset:0 atIndex:4];    [enc setBytes:&lff length:sizeof(lff) atIndex:5];
            [enc dispatchThreadgroups:MTLSizeMake(D_FF / 32, B, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            [enc setBuffer:W_up.sc offset:0 atIndex:0]; [enc setBuffer:W_up.qs offset:0 atIndex:1];
            [enc setBuffer:b_up offset:0 atIndex:4];
            [enc dispatchThreadgroups:MTLSizeMake(D_FF / 32, B, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            ElemParams epff = { B * D_FF };
            [enc setComputePipelineState:p_swig];
            [enc setBuffer:b_gate offset:0 atIndex:0]; [enc setBuffer:b_up offset:0 atIndex:1];
            [enc setBuffer:b_ffn offset:0 atIndex:2];  [enc setBytes:&epff length:sizeof(epff) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake((epff.n + 63) / 64, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];

            /* 6. E8M0 Quant(ffn) -> Down -> Residual Add */
            QuantParams qpff = { B * NB_FF };
            [enc setComputePipelineState:p_qnt];
            [enc setBuffer:b_ffn offset:0 atIndex:0]; [enc setBuffer:b_qsc offset:0 atIndex:1];
            [enc setBuffer:b_qqs offset:0 atIndex:2]; [enc setBytes:&qpff length:sizeof(qpff) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake((qpff.total_blocks + 31) / 32, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            QLinearParams ldn = { D, NB_FF, B, 0 };
            [enc setComputePipelineState:p_lin];
            [enc setBuffer:W_down.sc offset:0 atIndex:0]; [enc setBuffer:W_down.qs offset:0 atIndex:1];
            [enc setBuffer:b_qsc offset:0 atIndex:2];     [enc setBuffer:b_qqs offset:0 atIndex:3];
            [enc setBuffer:b_down offset:0 atIndex:4];    [enc setBytes:&ldn length:sizeof(ldn) atIndex:5];
            [enc dispatchThreadgroups:MTLSizeMake(D / 32, B, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            [enc setComputePipelineState:p_add];
            [enc setBuffer:b_hmid offset:0 atIndex:0]; [enc setBuffer:b_down offset:0 atIndex:1];
            [enc setBuffer:b_hout offset:0 atIndex:2]; [enc setBytes:&epd length:sizeof(epd) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake((epd.n + 63) / 64, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];

            /* 7. E8M0 Quant(h_out) -> LM Head */
            [enc setComputePipelineState:p_qnt];
            [enc setBuffer:b_hout offset:0 atIndex:0]; [enc setBuffer:b_qsc offset:0 atIndex:1];
            [enc setBuffer:b_qqs offset:0 atIndex:2];  [enc setBytes:&qpd length:sizeof(qpd) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake((qpd.total_blocks + 31) / 32, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            QLinearParams llm = { VOCAB, NB_D, B, 0 };
            [enc setComputePipelineState:p_lin];
            [enc setBuffer:W_lm.sc offset:0 atIndex:0]; [enc setBuffer:W_lm.qs offset:0 atIndex:1];
            [enc setBuffer:b_qsc offset:0 atIndex:2];   [enc setBuffer:b_qqs offset:0 atIndex:3];
            [enc setBuffer:b_log offset:0 atIndex:4];   [enc setBytes:&llm length:sizeof(llm) atIndex:5];
            [enc dispatchThreadgroups:MTLSizeMake(VOCAB / 32, B, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];

            [enc endEncoding];
            [cb commit];
            [cb waitUntilCompleted];
            require(cb.status == MTLCommandBufferStatusCompleted, "Metal transformer command buffer failed");
            return (double)(cb.GPUEndTime - cb.GPUStartTime);
        };

        /* Verify B=1 vs Zen 5 */
        run_layer(1);
        uint64_t hh1 = fnv1a_word32((const float *)b_hout.contents, D);
        uint64_t lh1 = fnv1a_word32((const float *)b_log.contents, VOCAB);
        uint32_t tok1 = greedy_argmax((const float *)b_log.contents, VOCAB);

        /* Verify B=16 vs Zen 5 */
        run_layer(BATCH);
        uint64_t hhB = fnv1a_word32((const float *)b_hout.contents, D);
        uint64_t lhB = fnv1a_word32((const float *)b_log.contents, VOCAB);
        uint64_t bhB = fnv1a_word32((const float *)b_hout.contents, BATCH * D);
        uint32_t tokB = greedy_argmax((const float *)b_log.contents, VOCAB);

        printf("[Metal 4 GPU] Llama-3 Complete Transformer Layer (D=%d, H=%d, T=%d, FF=%d, V=%d):\n",
               D, N_HEADS, T_KV, D_FF, VOCAB);
        printf("  B=1  hidden=%016llx logits=%016llx greedy_tok=%u\n",
               (unsigned long long)hh1, (unsigned long long)lh1, tok1);
        printf("  B=%d row0_h=%016llx row0_l=%016llx greedy_tok=%u | all_B_h=%016llx\n",
               BATCH, (unsigned long long)hhB, (unsigned long long)lhB, tokB, (unsigned long long)bhB);
        printf("  Zen5 hidden=%016llx logits=%016llx greedy_tok=%u | all_B_h=%016llx\n",
               (unsigned long long)kZen5Hidden, (unsigned long long)kZen5Logits,
               kZen5Tok0, (unsigned long long)kZen5AllBH);

        require(hh1 == kZen5Hidden && hhB == kZen5Hidden &&
                lh1 == kZen5Logits && lhB == kZen5Logits &&
                bhB == kZen5AllBH  && tok1 == kZen5Tok0 && tokB == kZen5Tok0,
                "Metal 4 GPU Transformer Layer hash mismatch vs Zen 5!");

        /* Benchmark B=1 and B=16 GPU latency (15 trials) */
        enum { WARM = 3, RUNS = 15 };
        double t1[RUNS], tB[RUNS];
        for (int w = 0; w < WARM; w++) { run_layer(1); run_layer(BATCH); }
        for (int r = 0; r < RUNS; r++) { t1[r] = run_layer(1); tB[r] = run_layer(BATCH); }
        double m1 = median_d(t1, RUNS) * 1e3;
        double mB = median_d(tB, RUNS) * 1e3;
        printf("[PASS] Metal 4 GPU Transformer Layer BIT-EXACT vs Zen 5 (0/8192 diffs across B=1..16!)\n");
        printf("       Metal 4 GPU Timing: B=1 %.3f ms (%.0f tok/s) | B=%d %.3f ms (%.0f tok/s)\n",
               m1, 1000.0 / m1, BATCH, mB, (1000.0 * BATCH) / mB);
    }
    return 0;
}
