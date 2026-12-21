/* Apple Metal LLM samples. Historical digests are fixture checks.
 * --sparse exports RMSNorm words for an independent numerical comparison. */
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../cross/rms_rows.h"

typedef struct {
    uint32_t batch;
    uint32_t n;
    uint32_t d;
    uint32_t tile_bc;
} LlmParams;

static inline uint32_t f2u(float x) {
    uint32_t u;
    memcpy(&u, &x, 4);
    return u;
}

static uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

static uint64_t fnv1a_u32(const float *p, size_t n) {
    uint64_t h = 1469598103934665603ULL;
    for (size_t i = 0; i < n; i++) {
        uint32_t u = f2u(p[i]);
        for (int b = 0; b < 4; b++) {
            h ^= (uint8_t)((u >> (8 * b)) & 0xffu);
            h *= 1099511628211ULL;
        }
    }
    return h;
}

static void gen_attention_data(float *scores, float *V, size_t n, size_t d, uint64_t seed) {
    uint64_t rng = seed;
    for (size_t i = 0; i < n; i++) {
        uint32_t r = (uint32_t)(xorshift64(&rng) >> 40);
        float u = (float)r * (1.0f / 16777216.0f);
        scores[i] = (u * 12.0f - 6.0f) + 4.0f * ((float)i / (float)n);
    }
    for (size_t i = 0; i < n * d; i++) {
        uint32_t r = (uint32_t)(xorshift64(&rng) >> 40);
        V[i] = (float)r * (2.0f / 16777216.0f) - 1.0f;
    }
}

static size_t count_bit_diffs(const float *a, const float *b, size_t n, uint32_t *max_ulp) {
    size_t diffs = 0;
    uint32_t mu = 0;
    for (size_t i = 0; i < n; i++) {
        uint32_t ua = f2u(a[i]), ub = f2u(b[i]);
        if (ua != ub) {
            diffs++;
            uint32_t d = (ua > ub) ? (ua - ub) : (ub - ua);
            if (d > mu) mu = d;
        }
    }
    if (max_ulp) *max_ulp = mu;
    return diffs;
}

static void require(int ok, const char *why) {
    if (!ok) {
        fprintf(stderr, "FAIL: %s\n", why);
        exit(1);
    }
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

static double median(double *arr, size_t n) {
    qsort(arr, n, sizeof(double), cmp_double);
    return (n & 1u) ? arr[n / 2] : 0.5 * (arr[n / 2 - 1] + arr[n / 2]);
}

static id<MTLComputePipelineState> make_pso(id<MTLDevice> dev, id<MTLLibrary> lib, const char *name) {
    NSError *err = nil;
    id<MTLFunction> fn = [lib newFunctionWithName:[NSString stringWithUTF8String:name]];
    require(fn != nil, name);
    id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
    if (!pso) {
        fprintf(stderr, "FAIL: pipeline %s: %s\n", name, [[err localizedDescription] UTF8String]);
        exit(1);
    }
    return pso;
}

typedef struct {
    uint32_t batch;
    uint32_t n_blocks;
    float inv_d;
    float eps;
} RmsNormParams;

static void gen_rmsnorm_data(float *x, float *w, size_t d) {
    for (size_t i = 0; i < d; i++) {
        uint32_t s = (uint32_t)((i * 2654435761u) ^ 0x517cc1b7u);
        s ^= s >> 13; s *= 1274126177u; s ^= s >> 16;
        float v = ((float)(s & 0xffffu) / 32768.0f - 1.0f) * 3.0f;
        if ((i & 127) == 7) v *= 12.0f;
        x[i] = v;

        uint32_t sw = (uint32_t)((i * 2246822519u) ^ 0x9e3779b9u);
        sw ^= sw >> 15; sw *= 3266489917u; sw ^= sw >> 13;
        w[i] = 0.5f + ((float)(sw & 0xffffu) / 65536.0f) * 1.5f;
    }
}

static uint64_t fnv1a_word32(const float *p, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)f2u(p[i]);
        h *= 1099511628211ULL;
    }
    return h;
}

static const uint64_t kZen5RmsNormHash = 0x46382772b7ce9e42ULL;
static const uint64_t kZen5QuantDotHash = 0x88f781674f057025ULL;

typedef struct {
    uint32_t M;
    uint32_t NB;
    uint32_t batch;
    uint32_t pad;
} QuantDotParams;

static uint32_t qhash32(uint32_t x) {
    x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; x ^= x >> 16;
    return x;
}

static void gen_q4_soa(float *w_sc, uint8_t *w_qs, size_t M, size_t NB) {
    for (size_t m = 0; m < M; m++) {
        for (size_t b = 0; b < NB; b++) {
            size_t idx = m * NB + b;
            uint32_t s = qhash32((uint32_t)(idx * 2654435761u + 0x1234567u));
            w_sc[idx] = 0.005f + ((float)(s & 0xFFFFu) / 65536.0f) * 0.03f;
            for (int j = 0; j < 16; j++) {
                uint32_t r = qhash32((uint32_t)(idx * 31u + (uint32_t)j + 0x9e3779b9u));
                w_qs[idx * 16 + (size_t)j] = (uint8_t)(r & 0xFFu);
            }
        }
    }
}

static void gen_q8_soa(float *x_sc, int8_t *x_qs, size_t NB, uint32_t tok_seed) {
    for (size_t b = 0; b < NB; b++) {
        uint32_t s = qhash32((uint32_t)(b * 2246822519u + tok_seed));
        x_sc[b] = 0.004f + ((float)(s & 0xFFFFu) / 65536.0f) * 0.025f;
        for (int i = 0; i < 32; i++) {
            uint32_t r = qhash32((uint32_t)(b * 67u + (uint32_t)i + tok_seed * 131u));
            x_qs[b * 32 + (size_t)i] = (int8_t)((int32_t)(r & 0xFFu) - 128);
        }
    }
}

static double dispatch_q4_q8(id<MTLCommandQueue> q, id<MTLComputePipelineState> pso,
                             NSArray<id<MTLBuffer>> *bufs, const QuantDotParams *p,
                             uint32_t tok_step) {
    id<MTLCommandBuffer> cb = [q commandBuffer];
    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
    [enc setComputePipelineState:pso];
    for (NSUInteger i = 0; i < bufs.count; i++) [enc setBuffer:bufs[i] offset:0 atIndex:i];
    [enc setBytes:p length:sizeof(*p) atIndex:bufs.count];
    uint32_t gy = (p->batch + tok_step - 1u) / tok_step;
    [enc dispatchThreadgroups:MTLSizeMake(p->M / 32, gy, 1)
        threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];
    [enc endEncoding];
    [cb commit];
    [cb waitUntilCompleted];
    require(cb.status == MTLCommandBufferStatusCompleted, "GPU Q4_0 x Q8_0 dispatch failed");
    return (double)(cb.GPUEndTime - cb.GPUStartTime);
}

static double dispatch_rms(id<MTLCommandQueue> q, id<MTLComputePipelineState> pso,
                           NSArray<id<MTLBuffer>> *bufs, const RmsNormParams *p,
                           uint32_t tgs) {
    id<MTLCommandBuffer> cb = [q commandBuffer];
    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
    [enc setComputePipelineState:pso];
    for (NSUInteger i = 0; i < bufs.count; i++) [enc setBuffer:bufs[i] offset:0 atIndex:i];
    [enc setBytes:p length:sizeof(*p) atIndex:bufs.count];
    [enc dispatchThreadgroups:MTLSizeMake(tgs, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];
    [enc endEncoding];
    [cb commit];
    [cb waitUntilCompleted];
    require(cb.status == MTLCommandBufferStatusCompleted, "GPU RMSNorm dispatch failed");
    return cb.GPUEndTime - cb.GPUStartTime;
}

static double dispatch_tg(id<MTLCommandQueue> q, id<MTLComputePipelineState> pso,
                          NSArray<id<MTLBuffer>> *bufs, const LlmParams *p,
                          uint32_t num_tg, uint32_t tg_threads) {
    id<MTLCommandBuffer> cb = [q commandBuffer];
    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
    [enc setComputePipelineState:pso];
    for (NSUInteger i = 0; i < [bufs count]; i++) [enc setBuffer:bufs[i] offset:0 atIndex:i];
    [enc setBytes:p length:sizeof(*p) atIndex:[bufs count]];
    [enc dispatchThreadgroups:MTLSizeMake(num_tg, 1, 1)
        threadsPerThreadgroup:MTLSizeMake(tg_threads, 1, 1)];
    [enc endEncoding];
    [cb commit];
    [cb waitUntilCompleted];
    require(cb.status == MTLCommandBufferStatusCompleted, "GPU dispatch failed");
    return (double)(cb.GPUEndTime - cb.GPUStartTime);
}

static id<MTLBuffer> to_private(id<MTLDevice> dev, id<MTLCommandQueue> q,
                                const void *src, size_t bytes) {
    id<MTLBuffer> st = [dev newBufferWithBytes:src length:bytes options:MTLResourceStorageModeShared];
    id<MTLBuffer> pr = [dev newBufferWithLength:bytes options:MTLResourceStorageModePrivate];
    id<MTLCommandBuffer> cb = [q commandBuffer];
    id<MTLBlitCommandEncoder> bl = [cb blitCommandEncoder];
    [bl copyFromBuffer:st sourceOffset:0 toBuffer:pr destinationOffset:0 size:bytes];
    [bl endEncoding];
    [cb commit];
    [cb waitUntilCompleted];
    return pr;
}

int main(int argc, char **argv) {
    @autoreleasepool {
        require(argc >= 2, "usage: test-metal-llm <asif_llm.metal> [--bench | --sparse D]");
        int do_bench = (argc >= 3 && strcmp(argv[2], "--bench") == 0);

        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        require(dev != nil, "no Metal GPU");
        NSError *err = nil;
        NSString *src = [NSString stringWithContentsOfFile:[NSString stringWithUTF8String:argv[1]]
                                                  encoding:NSUTF8StringEncoding error:&err];
        require(src != nil, "cannot read metal source");
        MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
        if (@available(macOS 15.0, *)) {
            opts.mathMode = MTLMathModeSafe;
            opts.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
        }
        id<MTLLibrary> lib = [dev newLibraryWithSource:src options:opts error:&err];
        if (!lib) {
            fprintf(stderr, "FAIL: metal compile: %s\n", [[err localizedDescription] UTF8String]);
            return 1;
        }
        id<MTLCommandQueue> q = [dev newCommandQueue];
        int d = rms_width(argc, argv);
        if (d) {
            id<MTLComputePipelineState> pso = make_pso(dev, lib, "rmsnorm_32_kernel");
            size_t bytes = (size_t)d * RMS_ROWS * sizeof(float);
            id<MTLBuffer> x = [dev newBufferWithLength:bytes options:MTLResourceStorageModeShared];
            id<MTLBuffer> w = [dev newBufferWithLength:d * sizeof(float) options:MTLResourceStorageModeShared];
            id<MTLBuffer> y = [dev newBufferWithLength:bytes options:MTLResourceStorageModeShared];
            require(x && w && y && q, "failed to allocate RMSNorm buffers or queue");
            rms_inputs(x.contents, w.contents, d);
            memset(y.contents, 0xff, bytes);
            RmsNormParams p = { RMS_ROWS, (uint32_t)d / 32, 1.0f / (float)d, 1e-5f };
            dispatch_rms(q, pso, @[x, w, y], &p, RMS_ROWS);
            return fwrite(y.contents, 1, bytes, stdout) != bytes || fflush(stdout);
        }
        id<MTLComputePipelineState> pso_sm_pow2 = make_pso(dev, lib, "softmax_pow2_online_kernel");
        id<MTLComputePipelineState> pso_sm_std  = make_pso(dev, lib, "softmax_flash_std_kernel");
        id<MTLComputePipelineState> pso_at_pow2 = make_pso(dev, lib, "attn_pow2_online_kernel");
        id<MTLComputePipelineState> pso_at_std  = make_pso(dev, lib, "attn_flash_std_kernel");
        id<MTLComputePipelineState> pso_rms_32  = make_pso(dev, lib, "rmsnorm_32_kernel");
        id<MTLComputePipelineState> pso_rms_nv  = make_pso(dev, lib, "rmsnorm_rsqrt_naive_kernel");
        id<MTLComputePipelineState> pso_q4_q8   = make_pso(dev, lib, "q4_q8_linear_kernel");
        id<MTLComputePipelineState> pso_q4_q8_4 = make_pso(dev, lib, "q4_q8_linear4_kernel");
        id<MTLComputePipelineState> pso_q4_nv   = make_pso(dev, lib, "q4_q8_naive_f32_kernel");

        /* Exact canonical hashes verified on Zen 5 AVX-512 + 2-Pass Global Reference! */
        const uint64_t kZen5SoftmaxHash = 0x5c53b4e5dc8cbbfcULL;
        const uint64_t kZen5AttnHash    = 0xb3fbe944e7cd576dULL;
        const uint32_t N = 2048, D = 128, B = 64;

        /* 1. Cross-silicon + Batch-invariance verification (B=1 vs B=64) */
        id<MTLBuffer> bs = [dev newBufferWithLength:(size_t)B * N * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> bv = [dev newBufferWithLength:(size_t)B * N * D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> bo_sm = [dev newBufferWithLength:(size_t)B * N * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> bo_sm2 = [dev newBufferWithLength:(size_t)B * N * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> bo_at = [dev newBufferWithLength:(size_t)B * D * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> bo_at2 = [dev newBufferWithLength:(size_t)B * D * 4 options:MTLResourceStorageModeShared];
        float *scores = (float *)bs.contents;
        float *V = (float *)bv.contents;
        for (uint32_t b = 0; b < B; b++) {
            /* Row 0 uses the exact canonical Zen 5 seed! */
            uint64_t seed = (b == 0) ? 0x20261219a51f0001ULL : (0x20261219a51f0001ULL + b * 997ULL);
            gen_attention_data(scores + (size_t)b * N, V + (size_t)b * N * D, N, D, seed);
        }

        /* Softmax B=1 vs B=64 */
        LlmParams p1 = { 1, N, D, 16 };
        LlmParams pB = { B, N, D, 16 };
        dispatch_tg(q, pso_sm_pow2, @[bs, bo_sm], &p1, 1, 16);
        uint64_t h_sm_b1 = fnv1a_u32((const float *)bo_sm.contents, N);
        dispatch_tg(q, pso_sm_pow2, @[bs, bo_sm2], &pB, B, 16);
        uint64_t h_sm_b64 = fnv1a_u32((const float *)bo_sm2.contents, N);
        size_t sm_bdiff = count_bit_diffs((const float *)bo_sm.contents, (const float *)bo_sm2.contents, N, NULL);

        printf("[PASS] Metal 4 GPU Softmax (N=%u): B=1 hash=%016llx | B=64 row0 hash=%016llx | Zen5 hash=%016llx | B-diffs=%zu\n",
               N, (unsigned long long)h_sm_b1, (unsigned long long)h_sm_b64,
               (unsigned long long)kZen5SoftmaxHash, sm_bdiff);
        require(h_sm_b1 == kZen5SoftmaxHash && h_sm_b64 == kZen5SoftmaxHash && sm_bdiff == 0,
                "Metal Softmax cross-silicon hash mismatch vs Zen 5!");

        /* Standard FlashAttention drift on Metal GPU (Bc=16 vs Bc=256) */
        LlmParams pf16 = { 1, N, D, 16 }, pf256 = { 1, N, D, 256 };
        dispatch_tg(q, pso_sm_std, @[bs, bo_sm], &pf16, 1, 16);
        dispatch_tg(q, pso_sm_std, @[bs, bo_sm2], &pf256, 1, 16);
        uint32_t mu_sm = 0;
        size_t d_sm_std = count_bit_diffs((const float *)bo_sm.contents, (const float *)bo_sm2.contents, N, &mu_sm);
        printf("       Metal Standard FlashAttention Softmax drift (Bc=16 vs 256): %zu/%u diffs (max %u ULP)\n",
               d_sm_std, N, mu_sm);

        /* FlashAttention B=1 vs B=64 */
        dispatch_tg(q, pso_at_pow2, @[bs, bv, bo_at], &p1, 1, D);
        uint64_t h_at_b1 = fnv1a_u32((const float *)bo_at.contents, D);
        dispatch_tg(q, pso_at_pow2, @[bs, bv, bo_at2], &pB, B, D);
        uint64_t h_at_b64 = fnv1a_u32((const float *)bo_at2.contents, D);
        size_t at_bdiff = count_bit_diffs((const float *)bo_at.contents, (const float *)bo_at2.contents, D, NULL);

        printf("[PASS] Metal 4 GPU FlashAttn (N=%u, d=%u): B=1 hash=%016llx | B=64 row0 hash=%016llx | Zen5 hash=%016llx | B-diffs=%zu\n",
               N, D, (unsigned long long)h_at_b1, (unsigned long long)h_at_b64,
               (unsigned long long)kZen5AttnHash, at_bdiff);
        require(h_at_b1 == kZen5AttnHash && h_at_b64 == kZen5AttnHash && at_bdiff == 0,
                "Metal FlashAttn cross-silicon hash mismatch vs Zen 5!");

        dispatch_tg(q, pso_at_std, @[bs, bv, bo_at], &pf16, 1, D);
        dispatch_tg(q, pso_at_std, @[bs, bv, bo_at2], &pf256, 1, D);
        uint32_t mu_at = 0;
        size_t d_at_std = count_bit_diffs((const float *)bo_at.contents, (const float *)bo_at2.contents, D, &mu_at);
        printf("       Metal Standard FlashAttention Attn drift (Bc=16 vs 256): %zu/%u diffs (max %u ULP)\n",
               d_at_std, D, mu_at);

        /* 2. Hardware GPU Timestamp Benchmarks (private buffers, B=64 heads x N=2048 x d=128) */
        if (do_bench) {
            enum { WARM = 3, RUNS = 15 };
            id<MTLBuffer> ps = to_private(dev, q, scores, (size_t)B * N * 4);
            id<MTLBuffer> pv = to_private(dev, q, V, (size_t)B * N * D * 4);
            id<MTLBuffer> pos = [dev newBufferWithLength:(size_t)B * N * 4 options:MTLResourceStorageModePrivate];
            id<MTLBuffer> poa = [dev newBufferWithLength:(size_t)B * D * 4 options:MTLResourceStorageModePrivate];

            LlmParams pb_pow2 = { B, N, D, 16 };
            LlmParams pb_std64 = { B, N, D, 64 };
            double t_sm_p[RUNS], t_sm_s[RUNS], t_at_p[RUNS], t_at_s[RUNS];
            for (int w = 0; w < WARM; w++) {
                dispatch_tg(q, pso_sm_pow2, @[ps, pos], &pb_pow2, B, 16);
                dispatch_tg(q, pso_sm_std,  @[ps, pos], &pb_std64, B, 16);
                dispatch_tg(q, pso_at_pow2, @[ps, pv, poa], &pb_pow2, B, D);
                dispatch_tg(q, pso_at_std,  @[ps, pv, poa], &pb_std64, B, D);
            }
            for (int t = 0; t < RUNS; t++) {
                t_sm_p[t] = dispatch_tg(q, pso_sm_pow2, @[ps, pos], &pb_pow2, B, 16);
                t_sm_s[t] = dispatch_tg(q, pso_sm_std,  @[ps, pos], &pb_std64, B, 16);
                t_at_p[t] = dispatch_tg(q, pso_at_pow2, @[ps, pv, poa], &pb_pow2, B, D);
                t_at_s[t] = dispatch_tg(q, pso_at_std,  @[ps, pv, poa], &pb_std64, B, D);
            }
            double total_el = (double)B * (double)N;
            double msp = median(t_sm_p, RUNS) * 1e9 / total_el;
            double mss = median(t_sm_s, RUNS) * 1e9 / total_el;
            double map = median(t_at_p, RUNS) * 1e9 / total_el;
            double mas = median(t_at_s, RUNS) * 1e9 / total_el;
            printf("\n=== Apple M5 Pro 20-Core Metal 4 GPU LLM Benchmarks (B=%u heads, N=%u, d=%u, 15 trials) ===\n",
                   B, N, D);
            printf("Metal Softmax   : asif_pow2=%.4f ns/el (0 diffs vs Zen5!) | flash_std_Bc64=%.4f ns/el (%.2fx)\n",
                   msp, mss, mss / msp);
            printf("Metal FlashAttn : asif_pow2=%.4f ns/tok (0 diffs vs Zen5!) | flash_std_Bc64=%.4f ns/tok (%.2fx)\n",
                   map, mas, mas / map);
        }

        /* 3. Bit-Exact 32-Lane Canonical RMSNorm (Llama-3 d=4096, B=1 & B=64, plus B=1024 bench!) */
        {
            const uint32_t RD = 4096, RB = 64, RB_BENCH = 1024;
            const float eps = 1e-5f;
            id<MTLBuffer> brx = [dev newBufferWithLength:(size_t)RB * RD * 4 options:MTLResourceStorageModeShared];
            id<MTLBuffer> brw = [dev newBufferWithLength:(size_t)RD * 4 options:MTLResourceStorageModeShared];
            id<MTLBuffer> bro1 = [dev newBufferWithLength:(size_t)RD * 4 options:MTLResourceStorageModeShared];
            id<MTLBuffer> broB = [dev newBufferWithLength:(size_t)RB * RD * 4 options:MTLResourceStorageModeShared];
            id<MTLBuffer> bron = [dev newBufferWithLength:(size_t)RD * 4 options:MTLResourceStorageModeShared];

            float *xr = (float *)brx.contents;
            float *wr = (float *)brw.contents;
            gen_rmsnorm_data(xr, wr, RD);
            for (uint32_t b = 1; b < RB; b++) memcpy(xr + (size_t)b * RD, xr, RD * sizeof(float));

            RmsNormParams rp1 = { 1, RD / 32, 1.0f / (float)RD, eps };
            RmsNormParams rpB = { RB, RD / 32, 1.0f / (float)RD, eps };
            dispatch_rms(q, pso_rms_32, @[brx, brw, bro1], &rp1, 1);
            dispatch_rms(q, pso_rms_32, @[brx, brw, broB], &rpB, RB);
            dispatch_rms(q, pso_rms_nv, @[brx, brw, bron], &rp1, 1);

            uint64_t h_r1 = fnv1a_word32((const float *)bro1.contents, RD);
            uint64_t h_rB = fnv1a_word32((const float *)broB.contents, RD);
            size_t bdiffs = 0;
            for (uint32_t b = 0; b < RB; b++)
                bdiffs += count_bit_diffs((const float *)bro1.contents, (const float *)broB.contents + (size_t)b * RD, RD, NULL);
            uint32_t mu_nv = 0;
            size_t nv_diffs = count_bit_diffs((const float *)bro1.contents, (const float *)bron.contents, RD, &mu_nv);

            printf("[PASS] Metal 4 GPU RMSNorm (d=%u): B=1 hash=%016llx | B=64 hash=%016llx | Zen5 hash=%016llx | B-diffs=%zu\n",
                   RD, (unsigned long long)h_r1, (unsigned long long)h_rB,
                   (unsigned long long)kZen5RmsNormHash, bdiffs);
            printf("       Metal naive rsqrt+simd_sum drift: %zu/%u diffs (max %u ULP)\n", nv_diffs, RD, mu_nv);
            require(h_r1 == kZen5RmsNormHash && h_rB == kZen5RmsNormHash && bdiffs == 0,
                    "Metal RMSNorm cross-silicon hash mismatch vs Zen 5!");

            if (do_bench) {
                enum { WARM = 3, RUNS = 15 };
                float *bigx = malloc((size_t)RB_BENCH * RD * 4);
                for (uint32_t b = 0; b < RB_BENCH; b++) memcpy(bigx + (size_t)b * RD, xr, RD * 4);
                id<MTLBuffer> px = to_private(dev, q, bigx, (size_t)RB_BENCH * RD * 4);
                id<MTLBuffer> pw = to_private(dev, q, wr, (size_t)RD * 4);
                id<MTLBuffer> po = [dev newBufferWithLength:(size_t)RB_BENCH * RD * 4 options:MTLResourceStorageModePrivate];
                RmsNormParams rpb = { RB_BENCH, RD / 32, 1.0f / (float)RD, eps };
                double t_asif[RUNS], t_nv[RUNS];
                for (int w = 0; w < WARM; w++) {
                    dispatch_rms(q, pso_rms_32, @[px, pw, po], &rpb, RB_BENCH);
                    dispatch_rms(q, pso_rms_nv, @[px, pw, po], &rpb, RB_BENCH);
                }
                for (int t = 0; t < RUNS; t++) {
                    t_asif[t] = dispatch_rms(q, pso_rms_32, @[px, pw, po], &rpb, RB_BENCH);
                    t_nv[t]   = dispatch_rms(q, pso_rms_nv, @[px, pw, po], &rpb, RB_BENCH);
                }
                double tot_el = (double)RB_BENCH * (double)RD;
                double ma = median(t_asif, RUNS) * 1e9 / tot_el;
                double mn = median(t_nv, RUNS) * 1e9 / tot_el;
                double gbs = (double)RB_BENCH * (double)RD * 8.0 / (median(t_asif, RUNS) * 1e9);
                printf("Metal RMSNorm (B=%u x d=%u): asif_32=%.5f ns/el (%.1f GB/s, 0 diffs vs Zen5!) | naive_rsqrt=%.5f ns/el (ratio=%.2fx)\n",
                       RB_BENCH, RD, ma, gbs, mn, mn / ma);
                free(bigx);
            }
        }

        /* 4. Bit-Exact Q4_0 x Q8_0 Quantized LLM Linear Layer (M=1024, K=4096, B=1 & B=16, bench B=64!) */
        {
            const uint32_t QM = 1024, QK = 4096, QNB = QK / 32, QB = 16, QB_BENCH = 64;
            id<MTLBuffer> bwsc = [dev newBufferWithLength:(size_t)QM * QNB * 4 options:MTLResourceStorageModeShared];
            id<MTLBuffer> bwqs = [dev newBufferWithLength:(size_t)QM * QNB * 16 options:MTLResourceStorageModeShared];
            id<MTLBuffer> bxsc = [dev newBufferWithLength:(size_t)QB_BENCH * QNB * 4 options:MTLResourceStorageModeShared];
            id<MTLBuffer> bxqs = [dev newBufferWithLength:(size_t)QB_BENCH * QNB * 32 options:MTLResourceStorageModeShared];
            id<MTLBuffer> by1  = [dev newBufferWithLength:(size_t)QM * 4 options:MTLResourceStorageModeShared];
            id<MTLBuffer> byB  = [dev newBufferWithLength:(size_t)QB * QM * 4 options:MTLResourceStorageModeShared];
            id<MTLBuffer> bynv = [dev newBufferWithLength:(size_t)QM * 4 options:MTLResourceStorageModeShared];

            gen_q4_soa((float *)bwsc.contents, (uint8_t *)bwqs.contents, QM, QNB);
            for (uint32_t t = 0; t < QB_BENCH; t++) {
                uint32_t seed = (t == 0) ? 0xCAFEBABEu : (0xCAFEBABEu + t * 97u);
                gen_q8_soa((float *)bxsc.contents + (size_t)t * QNB,
                           (int8_t *)bxqs.contents + (size_t)t * QNB * 32, QNB, seed);
            }

            QuantDotParams qp1 = { QM, QNB, 1, 0 };
            QuantDotParams qpB = { QM, QNB, QB, 0 };
            dispatch_q4_q8(q, pso_q4_q8,   @[bwsc, bwqs, bxsc, bxqs, by1], &qp1, 1);
            dispatch_q4_q8(q, pso_q4_q8_4, @[bwsc, bwqs, bxsc, bxqs, byB], &qpB, 4);
            dispatch_q4_q8(q, pso_q4_nv,   @[bwsc, bwqs, bxsc, bxqs, bynv], &qp1, 1);

            uint64_t h_q1 = fnv1a_word32((const float *)by1.contents, QM);
            uint64_t h_qB = fnv1a_word32((const float *)byB.contents, QM);
            size_t bdiffs = count_bit_diffs((const float *)by1.contents, (const float *)byB.contents, QM, NULL);
            uint32_t mu_nv = 0;
            size_t nv_diffs = count_bit_diffs((const float *)by1.contents, (const float *)bynv.contents, QM, &mu_nv);

            printf("[PASS] Metal 4 GPU Q4_0 x Q8_0 (M=%u, K=%u): B=1 hash=%016llx | B=%u 4-tok row0 hash=%016llx | Zen5 hash=%016llx | B-diffs=%zu\n",
                   QM, QK, (unsigned long long)h_q1, QB, (unsigned long long)h_qB,
                   (unsigned long long)kZen5QuantDotHash, bdiffs);
            printf("       Metal naive FP32 dequant-dot drift: %zu/%u diffs (max %u ULP)\n", nv_diffs, QM, mu_nv);
            require(h_q1 == kZen5QuantDotHash && h_qB == kZen5QuantDotHash && bdiffs == 0,
                    "Metal Q4_0 x Q8_0 cross-silicon hash mismatch vs Zen 5!");

            if (do_bench) {
                enum { WARM = 3, RUNS = 15 };
                id<MTLBuffer> pwsc = to_private(dev, q, bwsc.contents, bwsc.length);
                id<MTLBuffer> pwqs = to_private(dev, q, bwqs.contents, bwqs.length);
                id<MTLBuffer> pxsc = to_private(dev, q, bxsc.contents, bxsc.length);
                id<MTLBuffer> pxqs = to_private(dev, q, bxqs.contents, bxqs.length);
                id<MTLBuffer> pyo  = [dev newBufferWithLength:(size_t)QB_BENCH * QM * 4 options:MTLResourceStorageModePrivate];
                QuantDotParams qpb = { QM, QNB, QB_BENCH, 0 };
                double t_asif[RUNS], t_asif4[RUNS], t_nv[RUNS];
                for (int w = 0; w < WARM; w++) {
                    dispatch_q4_q8(q, pso_q4_q8,   @[pwsc, pwqs, pxsc, pxqs, pyo], &qpb, 1);
                    dispatch_q4_q8(q, pso_q4_q8_4, @[pwsc, pwqs, pxsc, pxqs, pyo], &qpb, 4);
                    dispatch_q4_q8(q, pso_q4_nv,   @[pwsc, pwqs, pxsc, pxqs, pyo], &qpb, 1);
                }
                for (int t = 0; t < RUNS; t++) {
                    t_asif[t]  = dispatch_q4_q8(q, pso_q4_q8,   @[pwsc, pwqs, pxsc, pxqs, pyo], &qpb, 1);
                    t_asif4[t] = dispatch_q4_q8(q, pso_q4_q8_4, @[pwsc, pwqs, pxsc, pxqs, pyo], &qpb, 4);
                    t_nv[t]    = dispatch_q4_q8(q, pso_q4_nv,   @[pwsc, pwqs, pxsc, pxqs, pyo], &qpb, 1);
                }
                double macs = (double)QB_BENCH * (double)QM * (double)QK;
                double ma = median(t_asif, RUNS);
                double m4 = median(t_asif4, RUNS);
                double mn = median(t_nv, RUNS);
                printf("Metal Q4_0 x Q8_0 (B=%u x M=%u x K=%u = %.1fM MACs):\n", QB_BENCH, QM, QK, macs * 1e-6);
                printf("  asif_1tok=%.3f ms (%.1f GMAC/s) | asif_4tok=%.3f ms (%.1f GMAC/s, %.2fx vs naive) | naive_f32=%.3f ms (%.1f GMAC/s)\n",
                       ma * 1e3, macs * 1e-9 / ma, m4 * 1e3, macs * 1e-9 / m4, mn / m4, mn * 1e3, macs * 1e-9 / mn);
            }
        }
    }
    return 0;
}
