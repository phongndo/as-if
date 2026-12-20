/* Apple M5 Pro 20-Core Metal 4 GPU Complete 14-Function Zero-FP64 0-ULP Math Core
 * Exhaustive All-2^32 GPU Verification, Apple Metal 4 Builtin Census & GPU-Timestamped Benchmark!
 *
 * Sweeps ALL 2^32 = 4,294,967,296 binary32 inputs per function on physical Metal 4 GPU
 * (which has ZERO FP64 hardware!) in 64M-element unified-memory chunks, checking every
 * single output bit-for-bit against CPU `as_if_*_cr` (12 threads) and counting every
 * single Apple Metal 4 native builtin / naive rounding error across all 2^32 inputs!
 */
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_cr.h"

#pragma STDC FP_CONTRACT OFF

static const char *FN_NAMES[100] = {
    "exp2f", "log2f", "sinf", "cosf", "tanhf", "erff",
    "sigmoidf", "siluf", "geluf", "expf", "logf", "atanf", "asinf", "acosf",
    "sinhf", "coshf", "asinhf", "atanhf", "expm1f", "log1pf", "exp10f", "log10f",
    "acoshf", "tanf", "erfcf", "sinpif", "cospif", "tanpif", "cbrtf", "rsqrtf",
    "exp2m1f", "log2p1f", "exp10m1f", "log10p1f", "asinpif", "acospif", "atanpif",
    "softplusf", "logsigf", "mishf", "normcdff", "erfcxf", "erfinvf", "ndtrif",
    "rcbrtf", "erfcinvf", "tgammaf", "lgammaf", "j0f", "j1f", "y0f", "y1f",
    "i0f", "i1f", "i0ef", "i1ef", "k0f", "k1f", "k0ef", "k1ef",
    "sincf", "logitf", "log1mexp", "digammaf",
    "trigamma", "logndtrf", "exprelf", "logerfcf",
    "lambrtw0", "cloglogf", "invclglg", "softsign",
    "e1f", "e1ef", "eluf", "seluf",
    "invsplus", "expnegsq", "gelutanh", "logcosh",
    "dawsnf", "rsqrt1pf", "sqrt1pm1", "hypot1f",
    "log1p_x", "tanh_x", "atan_x", "sinh_x",
    "sig_drv", "tanh_drv", "coshm1f", "lorentz",
    "normpdf", "lognpdf", "cauchyc", "cauchyp",
    "logcpdf", "lapcdf", "gumbcdf", "sechf"
};

static inline float cpu_cr_eval(uint32_t fid, float x) {
    switch (fid) {
        case 0u:  return as_if_exp2f_cr(x);
        case 1u:  return as_if_log2f_cr(x);
        case 2u:  return as_if_sinf_cr(x);
        case 3u:  return as_if_cosf_cr(x);
        case 4u:  return as_if_tanhf_cr(x);
        case 5u:  return as_if_erff_cr(x);
        case 6u:  return as_if_sigmoidf_cr(x);
        case 7u:  return as_if_siluf_cr(x);
        case 8u:  return as_if_geluf_cr(x);
        case 9u:  return as_if_expf_cr(x);
        case 10u: return as_if_logf_cr(x);
        case 11u: return as_if_atanf_cr(x);
        case 12u: return as_if_asinf_cr(x);
        case 13u: return as_if_acosf_cr(x);
        case 14u: return as_if_sinhf_cr(x);
        case 15u: return as_if_coshf_cr(x);
        case 16u: return as_if_asinhf_cr(x);
        case 17u: return as_if_atanhf_cr(x);
        case 18u: return as_if_expm1f_cr(x);
        case 19u: return as_if_log1pf_cr(x);
        case 20u: return as_if_exp10f_cr(x);
        case 21u: return as_if_log10f_cr(x);
        case 22u: return as_if_acoshf_cr(x);
        case 23u: return as_if_tanf_cr(x);
        case 24u: return as_if_erfcf_cr(x);
        case 25u: return as_if_sinpif_cr(x);
        case 26u: return as_if_cospif_cr(x);
        case 27u: return as_if_tanpif_cr(x);
        case 28u: return as_if_cbrtf_cr(x);
        case 29u: return as_if_rsqrtf_cr(x);
        case 30u: return as_if_exp2m1f_cr(x);
        case 31u: return as_if_log2p1f_cr(x);
        case 32u: return as_if_exp10m1f_cr(x);
        case 33u: return as_if_log10p1f_cr(x);
        case 34u: return as_if_asinpif_cr(x);
        case 35u: return as_if_acospif_cr(x);
        case 36u: return as_if_atanpif_cr(x);
        case 37u: return as_if_softplusf_cr(x);
        case 38u: return as_if_logsigmoidf_cr(x);
        case 39u: return as_if_mishf_cr(x);
        case 40u: return as_if_normcdff_cr(x);
        case 41u: return as_if_erfcxf_cr(x);
        case 42u: return as_if_erfinvf_cr(x);
        case 43u: return as_if_normcdfinvf_cr(x);
        case 44u: return as_if_rcbrtf_cr(x);
        case 45u: return as_if_erfcinvf_cr(x);
        case 46u: return as_if_tgammaf_cr(x);
        case 47u: return as_if_lgammaf_cr(x);
        case 48u: return as_if_j0f_cr(x);
        case 49u: return as_if_j1f_cr(x);
        case 50u: return as_if_y0f_cr(x);
        case 51u: return as_if_y1f_cr(x);
        case 52u: return as_if_i0f_cr(x);
        case 53u: return as_if_i1f_cr(x);
        case 54u: return as_if_i0ef_cr(x);
        case 55u: return as_if_i1ef_cr(x);
        case 56u: return as_if_k0f_cr(x);
        case 57u: return as_if_k1f_cr(x);
        case 58u: return as_if_k0ef_cr(x);
        case 59u: return as_if_k1ef_cr(x);
        case 60u: return as_if_sincf_cr(x);
        case 61u: return as_if_logitf_cr(x);
        case 62u: return as_if_log1mexpf_cr(x);
        case 63u: return as_if_digammaf_cr(x);
        case 64u: return as_if_trigammaf_cr(x);
        case 65u: return as_if_logndtrf_cr(x);
        case 66u: return as_if_exprelf_cr(x);
        case 67u: return as_if_logerfcf_cr(x);
        case 68u: return as_if_lambert_w0f_cr(x);
        case 69u: return as_if_cloglogf_cr(x);
        case 70u: return as_if_invcloglogf_cr(x);
        case 71u: return as_if_softsignf_cr(x);
        case 72u: return as_if_e1f_cr(x);
        case 73u: return as_if_e1ef_cr(x);
        case 74u: return as_if_eluf_cr(x);
        case 75u: return as_if_seluf_cr(x);
        case 76u: return as_if_invsoftplusf_cr(x);
        case 77u: return as_if_exp_neg_sqf_cr(x);
        case 78u: return as_if_gelu_tanhf_cr(x);
        case 79u: return as_if_logcoshf_cr(x);
        case 80u: return as_if_dawsnf_cr(x);
        case 81u: return as_if_rsqrt1pf_cr(x);
        case 82u: return as_if_sqrt1pm1f_cr(x);
        case 83u: return as_if_hypot1f_cr(x);
        case 84u: return as_if_log1p_div_xf_cr(x);
        case 85u: return as_if_tanh_over_xf_cr(x);
        case 86u: return as_if_atan_over_xf_cr(x);
        case 87u: return as_if_sinh_over_xf_cr(x);
        case 88u: return as_if_sigmoid_derivf_cr(x);
        case 89u: return as_if_tanh_derivf_cr(x);
        case 90u: return as_if_coshm1f_cr(x);
        case 91u: return as_if_lorentz_gammaf_cr(x);
        case 92u: return as_if_norm_pdf_f_cr(x);
        case 93u: return as_if_log_norm_pdf_f_cr(x);
        case 94u: return as_if_cauchy_cdff_cr(x);
        case 95u: return as_if_cauchy_pdff_cr(x);
        case 96u: return as_if_log_cauchy_pdff_cr(x);
        case 97u: return as_if_laplace_cdff_cr(x);
        case 98u: return as_if_gumbel_cdff_cr(x);
        default:  return as_if_sechf_cr(x);
    }
}

typedef struct {
    uint32_t fid;
    uint32_t base;
    uint32_t start;
    uint32_t count;
    const uint32_t *gpu_cr;
    const uint32_t *gpu_sfu;
    uint64_t errs_cr;
    uint64_t errs_sfu;
    uint32_t first_bad_u;
    uint32_t first_bad_gpu;
    uint32_t first_bad_ref;
} CheckJob;

static void *check_worker(void *vp) {
    CheckJob *J = (CheckJob *)vp;
    uint64_t ec = 0, es = 0;
    const uint32_t fid = J->fid;
    const uint32_t base = J->base;
    const uint32_t *gcr = J->gpu_cr;
    const uint32_t *gsfu = J->gpu_sfu;
    for (uint32_t i = J->start; i < J->start + J->count; i++) {
        uint32_t u = base + i;
        float x = asif_mc_u2f(u);
        uint32_t ref = asif_mc_f2u(cpu_cr_eval(fid, x));
        uint32_t uc = gcr[i];
        uint32_t us = gsfu[i];
        if ((ref & 0x7fffffffu) > 0x7f800000u) {
            if ((uc & 0x7fffffffu) <= 0x7f800000u) {
                if (ec == 0) { J->first_bad_u = u; J->first_bad_gpu = uc; J->first_bad_ref = ref; }
                ec++;
            }
            if ((us & 0x7fffffffu) <= 0x7f800000u) es++;
        } else {
            if (uc != ref) {
                if (ec == 0) { J->first_bad_u = u; J->first_bad_gpu = uc; J->first_bad_ref = ref; }
                ec++;
            }
            if (us != ref) es++;
        }
    }
    J->errs_cr = ec;
    J->errs_sfu = es;
    return NULL;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

int main(int argc, char **argv) {
    @autoreleasepool {
        const char *mpath = (argc > 1) ? argv[1] : "kernels/metal/asif_math_core_cr.metal";
        int start_fid = 6;
        int end_fid = 68;
        for (int a = 1; a < argc; a++) {
            if (strcmp(argv[a], "--all47") == 0 || strcmp(argv[a], "--all44") == 0) start_fid = 0;
            if (strcmp(argv[a], "--sinhcosh") == 0) { start_fid = 14; end_fid = 16; }
            if (strcmp(argv[a], "--asinhatanh") == 0) { start_fid = 16; end_fid = 18; }
            if (strcmp(argv[a], "--expm1log1p") == 0) { start_fid = 18; end_fid = 20; }
            if (strcmp(argv[a], "--exp10log10") == 0) { start_fid = 20; end_fid = 22; }
            if (strcmp(argv[a], "--acoshtan") == 0) { start_fid = 22; end_fid = 24; }
            if (strcmp(argv[a], "--erfcsinpi") == 0) { start_fid = 24; end_fid = 26; }
            if (strcmp(argv[a], "--cospitanpi") == 0) { start_fid = 26; end_fid = 28; }
            if (strcmp(argv[a], "--cbrtrsqrt") == 0) { start_fid = 28; end_fid = 30; }
            if (strcmp(argv[a], "--exp2m1log2p1") == 0) { start_fid = 30; end_fid = 32; }
            if (strcmp(argv[a], "--exp10m1log10p1") == 0) { start_fid = 32; end_fid = 34; }
            if (strcmp(argv[a], "--invtrigpi") == 0) { start_fid = 34; end_fid = 37; }
            if (strcmp(argv[a], "--dl40") == 0) { start_fid = 37; end_fid = 40; }
            if (strcmp(argv[a], "--normerfcx") == 0) { start_fid = 40; end_fid = 42; }
            if (strcmp(argv[a], "--erfinv") == 0) { start_fid = 42; end_fid = 44; }
            if (strcmp(argv[a], "--trillion") == 0) { start_fid = 44; end_fid = 47; }
            if (strcmp(argv[a], "--fifty") == 0) { start_fid = 47; end_fid = 50; }
            if (strcmp(argv[a], "--bessely") == 0) { start_fid = 50; end_fid = 52; }
            if (strcmp(argv[a], "--besseli") == 0) { start_fid = 52; end_fid = 56; }
            if (strcmp(argv[a], "--besselk") == 0) { start_fid = 56; end_fid = 60; }
            if (strcmp(argv[a], "--core64") == 0) { start_fid = 60; end_fid = 64; }
            if (strcmp(argv[a], "--core68") == 0) { start_fid = 64; end_fid = 68; }
            if (strcmp(argv[a], "--core72") == 0) { start_fid = 68; end_fid = 72; }
            if (strcmp(argv[a], "--core76") == 0) { start_fid = 72; end_fid = 76; }
            if (strcmp(argv[a], "--core80") == 0) { start_fid = 76; end_fid = 80; }
            if (strcmp(argv[a], "--core84") == 0) { start_fid = 80; end_fid = 84; }
            if (strcmp(argv[a], "--core88") == 0) { start_fid = 84; end_fid = 88; }
            if (strcmp(argv[a], "--core92") == 0) { start_fid = 88; end_fid = 92; }
            if (strcmp(argv[a], "--core96") == 0) { start_fid = 92; end_fid = 96; }
            if (strcmp(argv[a], "--core100") == 0) { start_fid = 96; end_fid = 100; }
        }
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) { fprintf(stderr, "No Metal device\n"); return 1; }
        printf("Metal 4 Device: %s\n", [[dev name] UTF8String]);
        id<MTLCommandQueue> queue = [dev newCommandQueue];
        NSError *err = nil;
        NSString *src = [NSString stringWithContentsOfFile:[NSString stringWithUTF8String:mpath]
                                                  encoding:NSUTF8StringEncoding error:&err];
        if (!src) { fprintf(stderr, "Read error: %s\n", [[err localizedDescription] UTF8String]); return 1; }
        MTLCompileOptions *opts = [MTLCompileOptions new];
        opts.mathMode = MTLMathModeSafe;
        opts.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
        id<MTLLibrary> lib = [dev newLibraryWithSource:src options:opts error:&err];
        if (!lib) { fprintf(stderr, "Metal compile error: %s\n", [[err localizedDescription] UTF8String]); return 1; }

        id<MTLComputePipelineState> p_sweep = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"k_math_core_sweep"] error:&err];
        id<MTLComputePipelineState> p_bench = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"k_math_core_bench"] error:&err];
        id<MTLComputePipelineState> p_eval  = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"k_math_core_eval"] error:&err];
        if (!p_sweep || !p_bench || !p_eval) {
            fprintf(stderr, "Pipeline error: %s\n", [[err localizedDescription] UTF8String]);
            return 1;
        }

        /* 1. Exhaustive All-2^32 GPU Sweep (64 chunks of 2^26 = 67,108,864 each) */
        const uint32_t CHUNK = 1u << 26;
        id<MTLBuffer> b_cr  = [dev newBufferWithLength:(size_t)CHUNK * 4u options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_sfu = [dev newBufferWithLength:(size_t)CHUNK * 4u options:MTLResourceStorageModeShared];
        const int NT = 12;
        uint64_t total_gpu_errs = 0, total_sfu_errs = 0;

        printf("\n=== Exhaustive All-2^32 Physical Metal 4 GPU Sweep (fid %d..%d) ===\n", start_fid, end_fid - 1);
        for (uint32_t fid = (uint32_t)start_fid; fid < (uint32_t)end_fid; fid++) {
            uint64_t f_cr = 0, f_sfu = 0;
            uint32_t first_u = 0, first_g = 0, first_r = 0;
            double gpu_ms = 0.0;
            for (uint32_t c = 0; c < 64u; c++) {
                uint32_t base = c * CHUNK;
                id<MTLCommandBuffer> cb = [queue commandBuffer];
                id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                [enc setComputePipelineState:p_sweep];
                [enc setBuffer:b_cr offset:0 atIndex:0];
                [enc setBuffer:b_sfu offset:0 atIndex:1];
                [enc setBytes:&base length:sizeof(base) atIndex:2];
                [enc setBytes:&fid length:sizeof(fid) atIndex:3];
                [enc setBytes:&CHUNK length:sizeof(CHUNK) atIndex:4];
                [enc dispatchThreads:MTLSizeMake(CHUNK, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                [enc endEncoding];
                [cb commit];
                [cb waitUntilCompleted];
                gpu_ms += (cb.GPUEndTime - cb.GPUStartTime) * 1e3;

                pthread_t th[12];
                CheckJob jobs[12];
                uint32_t slice = CHUNK / (uint32_t)NT;
                for (int t = 0; t < NT; t++) {
                    jobs[t].fid = fid;
                    jobs[t].base = base;
                    jobs[t].start = (uint32_t)t * slice;
                    jobs[t].count = (t == NT - 1) ? (CHUNK - jobs[t].start) : slice;
                    jobs[t].gpu_cr = (const uint32_t *)b_cr.contents;
                    jobs[t].gpu_sfu = (const uint32_t *)b_sfu.contents;
                    jobs[t].errs_cr = 0;
                    jobs[t].errs_sfu = 0;
                    pthread_create(&th[t], NULL, check_worker, &jobs[t]);
                }
                for (int t = 0; t < NT; t++) {
                    pthread_join(th[t], NULL);
                    if (jobs[t].errs_cr && f_cr == 0) {
                        first_u = jobs[t].first_bad_u;
                        first_g = jobs[t].first_bad_gpu;
                        first_r = jobs[t].first_bad_ref;
                    }
                    f_cr += jobs[t].errs_cr;
                    f_sfu += jobs[t].errs_sfu;
                }
            }
            total_gpu_errs += f_cr;
            total_sfu_errs += f_sfu;
            printf("%-9s: metal4_cr_errs=%llu/4294967296  metal4_builtin_errs=%12llu (%.3f%%)  gpu_sweep=%.1f ms",
                   FN_NAMES[fid], (unsigned long long)f_cr, (unsigned long long)f_sfu,
                   100.0 * (double)f_sfu / 4294967296.0, gpu_ms);
            if (f_cr) printf("  FIRST_BAD u=0x%08x gpu=0x%08x ref=0x%08x", first_u, first_g, first_r);
            printf("\n");
            fflush(stdout);
        }

        /* 2. Canonical Cross-Silicon Hash Check for asin/acos (65,536 points in [-1.25, 1.25]) */
        const uint32_t HN = 65536u;
        id<MTLBuffer> b_in = [dev newBufferWithLength:(size_t)HN * 4u options:MTLResourceStorageModeShared];
        uint32_t *pin = (uint32_t *)b_in.contents;
        for (uint32_t i = 0; i < HN; i++) {
            float x = -1.25f + (2.5f * (float)i) / 65535.0f;
            pin[i] = asif_mc_f2u(x);
        }
        for (uint32_t fid = 12u; fid < 14u; fid++) {
            id<MTLCommandBuffer> cb = [queue commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
            [enc setComputePipelineState:p_eval];
            [enc setBuffer:b_in offset:0 atIndex:0];
            [enc setBuffer:b_cr offset:0 atIndex:1];
            [enc setBuffer:b_sfu offset:0 atIndex:2];
            [enc setBytes:&fid length:sizeof(fid) atIndex:3];
            [enc setBytes:&HN length:sizeof(HN) atIndex:4];
            [enc dispatchThreads:MTLSizeMake(HN, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
            [enc endEncoding];
            [cb commit];
            [cb waitUntilCompleted];
            const uint32_t *out = (const uint32_t *)b_cr.contents;
            uint64_t h = 14695981039346656037ULL;
            for (uint32_t i = 0; i < HN; i++) {
                uint32_t uy = out[i];
                if ((uy & 0x7fffffffu) > 0x7f800000u) uy = 0x7fc00000u;
                h ^= uy; h *= 1099511628211ULL;
            }
            printf("hash %-6s = %016llx\n", FN_NAMES[fid], (unsigned long long)h);
        }

        /* 3. Hardware GPU-Timestamped Compute Benchmark for ALL 14 Functions (4M threads x 16 = 67.1M evals) */
        const uint32_t BN = 4u * 1024u * 1024u;
        id<MTLBuffer> b_sink = [dev newBufferWithLength:(size_t)BN * 4u options:MTLResourceStorageModeShared];
        printf("\n=== Physical Apple M5 Pro Metal 4 GPU Throughput (Zero FP64) ===\n");
        for (uint32_t fid = (uint32_t)(start_fid >= 14 ? start_fid : 0); fid < (uint32_t)end_fid; fid++) {
            double times[9];
            for (int r = 0; r < 9; r++) {
                id<MTLCommandBuffer> cb = [queue commandBuffer];
                id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                [enc setComputePipelineState:p_bench];
                [enc setBuffer:b_sink offset:0 atIndex:0];
                [enc setBytes:&fid length:sizeof(fid) atIndex:1];
                [enc setBytes:&BN length:sizeof(BN) atIndex:2];
                [enc dispatchThreads:MTLSizeMake(BN, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                [enc endEncoding];
                [cb commit];
                [cb waitUntilCompleted];
                times[r] = cb.GPUEndTime - cb.GPUStartTime;
            }
            qsort(times, 9, sizeof(double), cmp_double);
            double gelem_s = ((double)BN * 16.0) / (times[4] * 1e9);
            printf("%-9s: %.2f Gelem/s (%.3f ms for 67.1M evals)\n", FN_NAMES[fid], gelem_s, times[4] * 1e3);
            fflush(stdout);
        }
        printf("TOTAL metal4_cr_errs=%llu  metal4_builtin_errs=%llu\n",
               (unsigned long long)total_gpu_errs, (unsigned long long)total_sfu_errs);
        return (total_gpu_errs != 0) ? 1 : 0;
    }
}
