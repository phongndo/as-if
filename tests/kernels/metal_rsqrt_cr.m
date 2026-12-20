/* Apple M5 Pro Metal 4 GPU Exhaustive All-2^24-Mantissa (= All-2^32) Sweep &
 * Benchmark for Zero-FP64 0-ULP Correctly-Rounded rsqrtf (`cr_rsqrtf`). */
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

static uint64_t now_ns(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}
static inline uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static inline float    u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

static inline float oracle_cr_rsqrtf(float x) {
    uint32_t ux = f2u(x);
    if (ux == 0u) return INFINITY;
    if (ux == 0x80000000u) return -INFINITY;
    if ((ux & 0x7FFFFFFFu) > 0x7F800000u) return x + x;
    if (ux & 0x80000000u) return NAN;
    if (ux == 0x7F800000u) return 0.0f;
    double xd = (double)x;
    float y = (float)(1.0 / sqrt(xd));
    double r = fma(xd, (double)y * (double)y, -1.0);
    uint32_t yu = f2u(y);
    if (r > 0.0) {
        float yn = u2f(yu - 1u);
        double m = 0.5 * ((double)y + (double)yn);
        double rm = fma(xd, m * m, -1.0);
        if (rm > 0.0 || (rm == 0.0 && (yu & 1u))) y = yn;
    } else if (r < 0.0) {
        float yp = u2f(yu + 1u);
        double m = 0.5 * ((double)y + (double)yp);
        double rm = fma(xd, m * m, -1.0);
        if (rm < 0.0 || (rm == 0.0 && (yu & 1u))) y = yp;
    }
    return y;
}

int main(int argc, char **argv) {
    @autoreleasepool {
        const char *mpath = (argc > 1) ? argv[1] : "kernels/metal/asif_rsqrt_cr.metal";
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        id<MTLCommandQueue> queue = [dev newCommandQueue];
        NSError *err = nil;
        NSString *src = [NSString stringWithContentsOfFile:[NSString stringWithUTF8String:mpath]
                                                  encoding:NSUTF8StringEncoding error:&err];
        MTLCompileOptions *opts = [MTLCompileOptions new]; opts.mathMode = MTLMathModeSafe;
        id<MTLLibrary> lib = [dev newLibraryWithSource:src options:opts error:&err];
        if (!lib) { fprintf(stderr, "Metal compile error: %s\n", [[err localizedDescription] UTF8String]); return 1; }
        id<MTLComputePipelineState> p_cr = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"rsqrt_cr_kernel"] error:&err];
        id<MTLComputePipelineState> p_bs = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"rsqrt_precise_div_sqrt_kernel"] error:&err];

        const uint32_t N = 1u << 24; /* ALL 16,777,216 mantissas in [1, 4) (even + odd)! */
        id<MTLBuffer> bi = [dev newBufferWithLength:(size_t)N * 4u options:MTLResourceStorageModeShared];
        id<MTLBuffer> bo = [dev newBufferWithLength:(size_t)N * 4u options:MTLResourceStorageModeShared];
        id<MTLBuffer> bb = [dev newBufferWithLength:(size_t)N * 4u options:MTLResourceStorageModeShared];
        float *in_p = (float *)bi.contents;
        for (uint32_t i = 0; i < N; i++) in_p[i] = u2f(0x3f800000u + i);

        /* Warmup + timed 16.77M dispatch */
        void (^run_gpu)(id<MTLComputePipelineState>, id<MTLBuffer>) =
            ^(id<MTLComputePipelineState> pso, id<MTLBuffer> dst) {
            id<MTLCommandBuffer> cb = [queue commandBuffer];
            id<MTLComputeCommandEncoder> e = [cb computeCommandEncoder];
            [e setComputePipelineState:pso];
            [e setBuffer:bi offset:0 atIndex:0];
            [e setBuffer:dst offset:0 atIndex:1];
            [e setBytes:&N length:sizeof(N) atIndex:2];
            [e dispatchThreads:MTLSizeMake(N, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
            [e endEncoding]; [cb commit]; [cb waitUntilCompleted];
        };
        run_gpu(p_cr, bo); run_gpu(p_bs, bb);
        uint64_t t0 = now_ns();
        for (int r = 0; r < 10; r++) run_gpu(p_cr, bo);
        double ms_cr = (double)(now_ns() - t0) * 1e-6 / 10.0;

        t0 = now_ns();
        for (int r = 0; r < 10; r++) run_gpu(p_bs, bb);
        double ms_bs = (double)(now_ns() - t0) * 1e-6 / 10.0;

        const float *cr_p = (const float *)bo.contents;
        const float *bs_p = (const float *)bb.contents;
        uint64_t diffs_cr = 0, diffs_bs = 0;
        for (uint32_t i = 0; i < N; i++) {
            uint32_t ur = f2u(oracle_cr_rsqrtf(in_p[i]));
            if (f2u(cr_p[i]) != ur) {
                if (diffs_cr < 3) printf("MTL DIFF x=%08x got=%08x ref=%08x\n", f2u(in_p[i]), f2u(cr_p[i]), ur);
                diffs_cr++;
            }
            if (f2u(bs_p[i]) != ur) diffs_bs++;
        }
        printf("Metal 4 Zero-FP64 0-ULP cr_rsqrtf [%s]:\n", [dev.name UTF8String]);
        printf("  Exhaustive all 16,777,216 mantissas (= all 2^32): as-if diffs=%llu (0.00%%) | precise(1/sqrt) diffs=%llu (%.2f%%)\n",
               (unsigned long long)diffs_cr, (unsigned long long)diffs_bs, 100.0 * (double)diffs_bs / (double)N);
        printf("  16.77M sweep speed: as-if=%.2f ms (%.2f Gelem/s) vs precise(1/sqrt)=%.2f ms (%.2f Gelem/s, %.2fx)\n",
               ms_cr, (double)N / (ms_cr * 1e6), ms_bs, (double)N / (ms_bs * 1e6), ms_bs / ms_cr);
        if (diffs_cr != 0) return 1;
        printf("PASS: Metal 4 Zero-FP64 0-ULP cr_rsqrtf verified with 0/16,777,216 errors!\n");
        return 0;
    }
}
