/* One Metal thread per fixed scientific workload. The optional second
 * argument selects a per-word comparison against the MPFR output. */
#include "../training/compare.h"
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static uint64_t fnv_u32_arr(const uint32_t *a, int n) {
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < n; ++i) { h ^= (uint64_t)a[i]; h *= 1099511628211ULL; }
    return h;
}

static NSString *const SCILIN_MSL = @"\n"
"static inline float det_dot2_dev(device const float *a, int sa, device const float *b, int sb, int n) {\n"
"    float s = 0.0f, c = 0.0f;\n"
"    for (int i = 0; i < n; ++i) {\n"
"        float ai = a[i * sa], bi = b[i * sb];\n"
"        float p = ai * bi;\n"
"        float e = fma(ai, bi, -p);\n"
"        float t = s + p;\n"
"        float v = t - s;\n"
"        float q = (s - (t - v)) + (p - v);\n"
"        s = t;\n"
"        c = c + (q + e);\n"
"    }\n"
"    return s + c;\n"
"}\n"
"static inline float lcg_f32(thread uint *st) {\n"
"    *st = (*st) * 1664525u + 1013904223u;\n"
"    return ((float)(int)((*st) >> 8) * (1.0f / 8388608.0f)) - 1.0f;\n"
"}\n"
"kernel void k_fft1024(device float *re [[buffer(0)]], device float *im [[buffer(1)]],\n"
"                      device float *psd [[buffer(2)]], constant uint &naive [[buffer(3)]],\n"
"                      uint gid [[thread_position_in_grid]]) {\n"
"    if (gid != 0u) return;\n"
"    uint rng = 0x1024f00du;\n"
"    for (int i = 0; i < 1024; ++i) { re[i] = lcg_f32(&rng); im[i] = lcg_f32(&rng); }\n"
"    for (int i = 0; i < 1024; ++i) {\n"
"        int j = 0;\n"
"        for (int b = 0; b < 10; ++b) j = (j << 1) | ((i >> b) & 1);\n"
"        if (j > i) { float tr = re[i]; re[i] = re[j]; re[j] = tr; float ti = im[i]; im[i] = im[j]; im[j] = ti; }\n"
"    }\n"
"    for (int len = 2; len <= 1024; len <<= 1) {\n"
"        int half_len = len >> 1;\n"
"        float inv_half = precise::divide(1.0f, (float)half_len);\n"
"        for (int i = 0; i < 1024; i += len) {\n"
"            for (int k = 0; k < half_len; ++k) {\n"
"                float ang_pi = -((float)k * inv_half);\n"
"                float wr = naive ? cos(3.14159265358979323846f * ang_pi) : as_if_cospif_cr(ang_pi);\n"
"                float wi = naive ? sin(3.14159265358979323846f * ang_pi) : as_if_sinpif_cr(ang_pi);\n"
"                int u = i + k, v = i + k + half_len;\n"
"                float ur = re[u], ui = im[u], vr = re[v], vi = im[v];\n"
"                float tr = naive ? fma(vr, wr, -(vi * wi)) : ((vr * wr) - (vi * wi));\n"
"                float ti = naive ? fma(vr, wi, vi * wr)    : ((vr * wi) + (vi * wr));\n"
"                re[u] = ur + tr; im[u] = ui + ti; re[v] = ur - tr; im[v] = ui - ti;\n"
"            }\n"
"        }\n"
"    }\n"
"    for (int i = 0; i < 1024; ++i)\n"
"        psd[i] = naive ? fma(re[i], re[i], im[i] * im[i]) : ((re[i] * re[i]) + (im[i] * im[i]));\n"
"}\n"
"kernel void k_cholesky64(device float *A [[buffer(0)]], device float *L [[buffer(1)]],\n"
"                         device float *x_out [[buffer(2)]], device float *scratch [[buffer(3)]],\n"
"                         constant uint &naive [[buffer(4)]], uint gid [[thread_position_in_grid]]) {\n"
"    if (gid != 0u) return;\n"
"    device float *U = scratch;\n"
"    device float *invd = scratch + 512;\n"
"    device float *b = scratch + 576;\n"
"    device float *y = scratch + 640;\n"
"    uint rng = 0xc01e5640u;\n"
"    for (int i = 0; i < 64; ++i) {\n"
"        b[i] = lcg_f32(&rng);\n"
"        for (int k = 0; k < 8; ++k) U[i * 8 + k] = lcg_f32(&rng) * 0.5f;\n"
"    }\n"
"    for (int i = 0; i < 64; ++i) {\n"
"        for (int j = 0; j < 64; ++j) {\n"
"            float s = det_dot2_dev(U + i * 8, 1, U + j * 8, 1, 8) * 0.25f;\n"
"            if (i == j) s = s + 8.0f;\n"
"            A[i * 64 + j] = s; L[i * 64 + j] = 0.0f;\n"
"        }\n"
"    }\n"
"    for (int j = 0; j < 64; ++j) {\n"
"        float sum = 0.0f;\n"
"        if (naive) { for (int k = 0; k < j; ++k) sum = fma(L[j * 64 + k], L[j * 64 + k], sum); }\n"
"        else       { sum = det_dot2_dev(L + j * 64, 1, L + j * 64, 1, j); }\n"
"        float diag = A[j * 64 + j] - sum;\n"
"        float r = naive ? rsqrt(diag) : as_if_rsqrtf_cr(diag);\n"
"        invd[j] = r;\n"
"        L[j * 64 + j] = diag * r;\n"
"        for (int i = j + 1; i < 64; ++i) {\n"
"            float dot = 0.0f;\n"
"            if (naive) { for (int k = 0; k < j; ++k) dot = fma(L[i * 64 + k], L[j * 64 + k], dot); }\n"
"            else       { dot = det_dot2_dev(L + i * 64, 1, L + j * 64, 1, j); }\n"
"            L[i * 64 + j] = (A[i * 64 + j] - dot) * r;\n"
"        }\n"
"    }\n"
"    for (int i = 0; i < 64; ++i) {\n"
"        float dot = 0.0f;\n"
"        if (naive) { for (int k = 0; k < i; ++k) dot = fma(L[i * 64 + k], y[k], dot); }\n"
"        else       { dot = det_dot2_dev(L + i * 64, 1, y, 1, i); }\n"
"        y[i] = (b[i] - dot) * invd[i];\n"
"    }\n"
"    for (int i = 63; i >= 0; --i) {\n"
"        float s = 0.0f, c = 0.0f;\n"
"        for (int j = i + 1; j < 64; ++j) {\n"
"            if (naive) { s = fma(L[j * 64 + i], x_out[j], s); }\n"
"            else {\n"
"                float p = L[j * 64 + i] * x_out[j];\n"
"                float e = fma(L[j * 64 + i], x_out[j], -p);\n"
"                float t = s + p; float v = t - s; float q = (s - (t - v)) + (p - v);\n"
"                s = t; c = c + (q + e);\n"
"            }\n"
"        }\n"
"        x_out[i] = (y[i] - (s + c)) * invd[i];\n"
"    }\n"
"}\n"
"kernel void k_flash_bwd64(device float *buf [[buffer(0)]], constant uint &naive [[buffer(1)]],\n"
"                          uint gid [[thread_position_in_grid]]) {\n"
"    if (gid != 0u) return;\n"
"    device float *Q  = buf + 0 * 4096;\n"
"    device float *K  = buf + 1 * 4096;\n"
"    device float *V  = buf + 2 * 4096;\n"
"    device float *dO = buf + 3 * 4096;\n"
"    device float *P  = buf + 4 * 4096;\n"
"    device float *O  = buf + 5 * 4096;\n"
"    device float *dS = buf + 6 * 4096;\n"
"    device float *dQ = buf + 7 * 4096;\n"
"    device float *dK = buf + 8 * 4096;\n"
"    device float *dV = buf + 9 * 4096;\n"
"    device float *Dm = buf + 10 * 4096;\n"
"    device float *sc = buf + 10 * 4096 + 64;\n"
"    uint rng = 0xf1a54b2du;\n"
"    for (int i = 0; i < 4096; ++i) {\n"
"        Q[i] = lcg_f32(&rng) * 0.5f; K[i] = lcg_f32(&rng) * 0.5f;\n"
"        V[i] = lcg_f32(&rng) * 0.5f; dO[i] = lcg_f32(&rng) * 0.5f;\n"
"    }\n"
"    float scale = 0.125f;\n"
"    float scale_log2 = as_type<float>(0x3e38aa3bu);\n"
"    for (int i = 0; i < 64; ++i) {\n"
"        float mx = -1e30f;\n"
"        for (int j = 0; j <= i; ++j) {\n"
"            float d = 0.0f;\n"
"            if (naive) { for (int k = 0; k < 64; ++k) d = fma(Q[i*64+k], K[j*64+k], d); }\n"
"            else       { d = det_dot2_dev(Q + i*64, 1, K + j*64, 1, 64); }\n"
"            float s = d * scale_log2;\n"
"            sc[j] = s; if (s > mx) mx = s;\n"
"        }\n"
"        float lsum = 0.0f;\n"
"        for (int j = 0; j <= i; ++j) {\n"
"            float e = naive ? exp2(sc[j] - mx) : as_if_exp2f_cr(sc[j] - mx);\n"
"            P[i*64+j] = e; lsum = lsum + e;\n"
"        }\n"
"        for (int j = i + 1; j < 64; ++j) P[i*64+j] = 0.0f;\n"
"        float inv_l = precise::divide(1.0f, lsum);\n"
"        for (int j = 0; j <= i; ++j) P[i*64+j] = P[i*64+j] * inv_l;\n"
"        for (int k = 0; k < 64; ++k) {\n"
"            if (naive) { float a = 0.0f; for (int j = 0; j <= i; ++j) a = fma(P[i*64+j], V[j*64+k], a); O[i*64+k] = a; }\n"
"            else       { O[i*64+k] = det_dot2_dev(P + i*64, 1, V + k, 64, i + 1); }\n"
"        }\n"
"    }\n"
"    for (int i = 0; i < 64; ++i) {\n"
"        Dm[i] = det_dot2_dev(dO + i*64, 1, O + i*64, 1, 64);\n"
"        for (int j = 0; j <= i; ++j) {\n"
"            float dp = det_dot2_dev(dO + i*64, 1, V + j*64, 1, 64);\n"
"            dS[i*64+j] = (P[i*64+j] * (dp - Dm[i])) * scale;\n"
"        }\n"
"        for (int j = i + 1; j < 64; ++j) dS[i*64+j] = 0.0f;\n"
"    }\n"
"    for (int i = 0; i < 64; ++i)\n"
"        for (int k = 0; k < 64; ++k)\n"
"            dQ[i*64+k] = det_dot2_dev(dS + i*64, 1, K + k, 64, i + 1);\n"
"    for (int j = 0; j < 64; ++j)\n"
"        for (int k = 0; k < 64; ++k) {\n"
"            dK[j*64+k] = det_dot2_dev(dS + j*64 + j, 64, Q + j*64 + k, 64, 64 - j);\n"
"            dV[j*64+k] = det_dot2_dev(P + j*64 + j,  64, dO + j*64 + k, 64, 64 - j);\n"
"        }\n"
"}\n"
"kernel void k_dot2_gemm64(device float *A [[buffer(0)]], device float *B [[buffer(1)]],\n"
"                          device float *C [[buffer(2)]], constant uint &naive [[buffer(3)]],\n"
"                          uint gid [[thread_position_in_grid]]) {\n"
"    if (gid != 0u) return;\n"
"    uint rng = 0xd0726e33u;\n"
"    for (int i = 0; i < 4096; ++i) { A[i] = lcg_f32(&rng); B[i] = lcg_f32(&rng); }\n"
"    for (int i = 0; i < 64; ++i)\n"
"        for (int j = 0; j < 64; ++j) {\n"
"            if (naive) { float a = 0.0f; for (int k = 0; k < 64; ++k) a = fma(A[i*64+k], B[k*64+j], a); C[i*64+j] = a; }\n"
"            else       { C[i*64+j] = det_dot2_dev(A + i*64, 1, B + j, 64, 64); }\n"
"        }\n"
"}\n";

int main(int argc, char **argv) {
    @autoreleasepool {
        if (argc > 3) return 2;
        scientific_open(argc == 3 ? argv[2] : NULL);
        const char *mpath = (argc > 1) ? argv[1] : "kernels/metal/asif_math_core_cr.metal";
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) { fprintf(stderr, "No Metal device\n"); return 1; }
        printf("Metal device: %s\n", [[dev name] UTF8String]);
        id<MTLCommandQueue> q = [dev newCommandQueue];
        NSError *err = nil;
        NSString *base = [NSString stringWithContentsOfFile:[NSString stringWithUTF8String:mpath]
                                                   encoding:NSUTF8StringEncoding error:&err];
        if (!base) { fprintf(stderr, "Read error: %s\n", [[err localizedDescription] UTF8String]); return 1; }
        NSString *full = [base stringByAppendingString:SCILIN_MSL];
        MTLCompileOptions *opts = [MTLCompileOptions new];
        opts.mathMode = MTLMathModeSafe;
        opts.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
        id<MTLLibrary> lib = [dev newLibraryWithSource:full options:opts error:&err];
        if (!lib) { fprintf(stderr, "Metal compile error: %s\n", [[err localizedDescription] UTF8String]); return 1; }

        id<MTLComputePipelineState> p_fft  = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"k_fft1024"] error:&err];
        id<MTLComputePipelineState> p_chol = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"k_cholesky64"] error:&err];
        id<MTLComputePipelineState> p_fbwd = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"k_flash_bwd64"] error:&err];
        id<MTLComputePipelineState> p_gemm = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"k_dot2_gemm64"] error:&err];
        if (!p_fft || !p_chol || !p_fbwd || !p_gemm) { fprintf(stderr, "Pipeline error\n"); return 1; }

        id<MTLBuffer> b_re = [dev newBufferWithLength:1024*4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_im = [dev newBufferWithLength:1024*4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_ps = [dev newBufferWithLength:1024*4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_A  = [dev newBufferWithLength:4096*4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_L  = [dev newBufferWithLength:4096*4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_x  = [dev newBufferWithLength:64*4   options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_sc = [dev newBufferWithLength:1024*4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_fb = [dev newBufferWithLength:42000*4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_B  = [dev newBufferWithLength:4096*4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_C  = [dev newBufferWithLength:4096*4 options:MTLResourceStorageModeShared];

        if (!q || !b_re || !b_im || !b_ps || !b_A || !b_L || !b_x ||
            !b_sc || !b_fb || !b_B || !b_C) {
            fprintf(stderr, "Metal queue or buffer creation failed\n");
            return 1;
        }
        uint32_t det_re[1024], det_im[1024], det_ps[1024], det_L[4096], det_x[64], det_O[4096], det_dQ[4096], det_C[4096];
        int fail = 0;

        for (uint32_t naive = 0; naive <= 1; ++naive) {
            id<MTLCommandBuffer> cb = [q commandBuffer];
            id<MTLComputeCommandEncoder> e = [cb computeCommandEncoder];
            if (!e) { fprintf(stderr, "Metal encoder creation failed\n"); return 1; }
            [e setComputePipelineState:p_fft]; [e setBuffer:b_re offset:0 atIndex:0]; [e setBuffer:b_im offset:0 atIndex:1]; [e setBuffer:b_ps offset:0 atIndex:2]; [e setBytes:&naive length:4 atIndex:3];
            [e dispatchThreads:MTLSizeMake(1,1,1) threadsPerThreadgroup:MTLSizeMake(1,1,1)];
            [e setComputePipelineState:p_chol]; [e setBuffer:b_A offset:0 atIndex:0]; [e setBuffer:b_L offset:0 atIndex:1]; [e setBuffer:b_x offset:0 atIndex:2]; [e setBuffer:b_sc offset:0 atIndex:3]; [e setBytes:&naive length:4 atIndex:4];
            [e dispatchThreads:MTLSizeMake(1,1,1) threadsPerThreadgroup:MTLSizeMake(1,1,1)];
            [e setComputePipelineState:p_fbwd]; [e setBuffer:b_fb offset:0 atIndex:0]; [e setBytes:&naive length:4 atIndex:1];
            [e dispatchThreads:MTLSizeMake(1,1,1) threadsPerThreadgroup:MTLSizeMake(1,1,1)];
            [e setComputePipelineState:p_gemm]; [e setBuffer:b_A offset:0 atIndex:0]; [e setBuffer:b_B offset:0 atIndex:1]; [e setBuffer:b_C offset:0 atIndex:2]; [e setBytes:&naive length:4 atIndex:3];
            [e dispatchThreads:MTLSizeMake(1,1,1) threadsPerThreadgroup:MTLSizeMake(1,1,1)];
            [e endEncoding]; [cb commit]; [cb waitUntilCompleted];

            if (cb.status != MTLCommandBufferStatusCompleted) {
                fprintf(stderr, "Metal command failed: %s\n", [[cb.error description] UTF8String]);
                return 1;
            }

            const uint32_t *pre = (const uint32_t *)[b_re contents];
            const uint32_t *pim = (const uint32_t *)[b_im contents];
            const uint32_t *pps = (const uint32_t *)[b_ps contents];
            const uint32_t *pL  = (const uint32_t *)[b_L contents];
            const uint32_t *px  = (const uint32_t *)[b_x contents];
            const uint32_t *pfb = (const uint32_t *)[b_fb contents];
            const uint32_t *pC  = (const uint32_t *)[b_C contents];

            if (naive == 0) {
                memcpy(det_re, pre, 1024*4); memcpy(det_im, pim, 1024*4); memcpy(det_ps, pps, 1024*4);
                memcpy(det_L, pL, 4096*4); memcpy(det_x, px, 64*4);
                memcpy(det_O, pfb + 5*4096, 4096*4); memcpy(det_dQ, pfb + 7*4096, 4096*4);
                memcpy(det_C, pC, 4096*4);
                uint64_t h_fft = fnv_u32_arr(pre, 1024) ^ (fnv_u32_arr(pim, 1024) * 0x9e3779b97f4a7c15ULL);
                uint64_t h_psd = fnv_u32_arr(pps, 1024);
                uint64_t h_L   = fnv_u32_arr(pL, 4096);
                uint64_t h_x   = fnv_u32_arr(px, 64);
                uint64_t h_O   = fnv_u32_arr(pfb + 5*4096, 4096);
                uint64_t h_dQ  = fnv_u32_arr(pfb + 7*4096, 4096);
                uint64_t h_dK  = fnv_u32_arr(pfb + 8*4096, 4096);
                uint64_t h_dV  = fnv_u32_arr(pfb + 9*4096, 4096);
                uint64_t h_C   = fnv_u32_arr(pC, 4096);
                scientific_plane("real", pre, 1024);
                scientific_plane("imag", pim, 1024);
                scientific_plane("psd", pps, 1024);
                scientific_plane("L", pL, 4096);
                scientific_plane("x", px, 64);
                const char *names[] = {"Q","K","V","dO","P","O","dS","dQ","dK","dV"};
                for (int i = 0; i < 10; ++i) scientific_plane(names[i], pfb+i*4096, 4096);
                scientific_plane("D", pfb+10*4096, 64);
                scientific_plane("C", pC, 4096);
                scientific_close();
                int ok = scientific_digests(h_fft, h_psd, h_L, h_x, h_O, h_dQ, h_dK, h_dV, h_C);
                if (!ok) fail = 1;
                printf("metal4-scilin-det (%s):\n", ok ? "nine digests match" : "MISMATCH");
                printf("  fft1024   : h_fft=%016llx h_psd=%016llx\n", (unsigned long long)h_fft, (unsigned long long)h_psd);
                printf("  cholesky64: h_L  =%016llx h_x  =%016llx\n", (unsigned long long)h_L, (unsigned long long)h_x);
                printf("  attention64: h_O  =%016llx h_dQ =%016llx h_dK=%016llx h_dV=%016llx\n",
                       (unsigned long long)h_O, (unsigned long long)h_dQ, (unsigned long long)h_dK, (unsigned long long)h_dV);
                printf("  dot2gemm64: h_C  =%016llx\n", (unsigned long long)h_C);
            } else {
                int d_fft = 0, d_ps = 0, d_L = 0, d_x = 0, d_O = 0, d_dQ = 0, d_C = 0;
                for (int i = 0; i < 1024; ++i) { if (pre[i] != det_re[i] || pim[i] != det_im[i]) ++d_fft; if (pps[i] != det_ps[i]) ++d_ps; }
                for (int i = 0; i < 4096; ++i) { if (pL[i] != det_L[i]) ++d_L; if (pfb[5*4096+i] != det_O[i]) ++d_O; if (pfb[7*4096+i] != det_dQ[i]) ++d_dQ; if (pC[i] != det_C[i]) ++d_C; }
                for (int i = 0; i < 64; ++i) if (px[i] != det_x[i]) ++d_x;
                printf("  naive_metal4_sfu_fma_drift: fft=%d/1024 psd=%d/1024 L=%d/4096 x=%d/64 O=%d/4096 dQ=%d/4096 gemm=%d/4096\n",
                       d_fft, d_ps, d_L, d_x, d_O, d_dQ, d_C);
            }
        }
        return fail;
    }
}
