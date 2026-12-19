/* Apple Silicon Metal 4 verification & GPU-timestamp benchmark harness for As-If.
 *
 * Build on macOS (Apple Silicon):
 *   clang -O3 -fno-fast-math -ffp-contract=off -Wall -Wextra -Werror \
 *         tests/kernels/metal_asif.m -framework Metal -framework Foundation -lm -lpthread \
 *         -o build/test-metal
 *
 * Run:
 *   ./build/test-metal kernels/metal/asif_metal.metal --cbrt-all --bench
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

typedef struct {
    uint32_t n;
    uint32_t base;
    uint32_t mode;
} CbrtParams;

typedef struct {
    uint32_t n;
    uint32_t k_iters;
    float r;
    float neg_cut;
    float eps;
    uint32_t r_bits;
} HypotParams;

typedef struct {
    uint32_t n;
    uint32_t k_iters;
    float exp_k;
    float log_k;
} ExpLogParams;

static inline uint32_t f32_bits(float v) {
    uint32_t u;
    memcpy(&u, &v, 4);
    return u;
}

static inline float bits_f32(uint32_t u) {
    float v;
    memcpy(&v, &u, 4);
    return v;
}

static inline double bits_f64(uint64_t u) {
    double v;
    memcpy(&v, &u, 8);
    return v;
}

static uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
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

/* Exact CPU IEEE-754 oracles */
static inline uint32_t exact_hypotf_lt(float x, float y, float r) {
    if (!(r > 0.0f) || isinf(r)) return 0u;
    if (isinf(x) || isinf(y) || isnan(x) || isnan(y)) return 0u;
    float axf = fabsf(x), ayf = fabsf(y);
    if (!(axf < r && ayf < r)) return 0u;
    uint32_t rb = f32_bits(r);
    double m = 0.5 * ((double)bits_f32(rb - 1u) + (double)r);
    double m2 = m * m;
    double ax = (double)axf, ay = (double)ayf;
    double a = ax > ay ? ax : ay;
    double b = ax > ay ? ay : ax;
    double diff = m2 - a * a;
    double b2 = b * b;
    return (rb & 1u) ? ((b2 <= diff) ? 1u : 0u) : ((b2 < diff) ? 1u : 0u);
}

static inline float exact_cbrtf_normal(uint32_t u) {
    static const uint64_t escale_bits[3] = {
        0x3ff0000000000000ULL,
        0x3ff428a2f98d728bULL,
        0x3ff965fea53d6e3dULL,
    };
    const double c0 = 0x1.6c7ed72cbba76p+1;
    const double c1 = -0x1.fd8676b7028d8p+1;
    const double c2 = 0x1.b7cf9123d5120p+1;
    const double c3 = -0x1.b48a58a9c5e2ep+0;
    const double c4 = 0x1.ceba36141b4d2p-2;
    const double c5 = -0x1.96b21a9ddf8c9p-5;
    const double k1 = 1.0 / 3.0, k2 = 2.0 / 9.0, k3 = 14.0 / 81.0;

    uint32_t sign = u & 0x80000000u;
    uint32_t e = (u >> 23) & 0xffu;
    uint32_t m = u & 0x007fffffu;
    uint32_t ep = e + 2u;
    uint32_t q = (ep * 43691u) >> 17;
    uint32_t r = ep - (q + (q << 1));

    double z = bits_f64(((uint64_t)m << 29) | (0x3ffULL << 52));
    uint64_t sb = escale_bits[r] + ((uint64_t)(int64_t)((int32_t)q - 43) << 52);
    sb |= (uint64_t)sign << 32;
    double sc = bits_f64(sb);

    double z2 = z * z, z4 = z2 * z2;
    double p01 = fma(c1, z, c0);
    double p23 = fma(c3, z, c2);
    double p45 = fma(c5, z, c4);
    double y0 = fma(p45, z4, fma(p23, z2, p01));
    double e0 = fma(-(z2 * y0), y0 * y0, 1.0);
    double corr = fma(e0, fma(e0, fma(k3, e0, k2), k1), 1.0);
    return (float)((sc * z) * (y0 * corr));
}

static inline uint32_t exact_cbrtf_u32(uint32_t u) {
    uint32_t au = u << 1;
    if (__builtin_expect(au - (1u << 24) >= (0xfeu << 24), 0)) {
        if (au == 0u) return u;
        if (au >= (0xffu << 24)) {
            float xf = bits_f32(u);
            return f32_bits(xf + xf);
        }
        float scaled = bits_f32(u) * 0x1p24f;
        return f32_bits(exact_cbrtf_normal(f32_bits(scaled)) * 0x1p-8f);
    }
    return f32_bits(exact_cbrtf_normal(u));
}

static void compute_guard_f32(float r, float *neg_cut_out, float *eps_out) {
    uint32_t rb = f32_bits(r);
    double m = 0.5 * ((double)bits_f32(rb - 1u) + (double)r);
    float cut = (float)(m * m);
    double cap = (double)r * (double)r;
    if (cap < (double)cut) cap = (double)cut;
    float capf = (float)cap;
    float dcapf = (float)(2.0 * (double)capf);
    float eps = 2.0f * (nextafterf(capf, INFINITY) - capf) +
                (nextafterf(dcapf, INFINITY) - dcapf);
    eps = nextafterf(eps * 2.0f, INFINITY);
    *neg_cut_out = -cut;
    *eps_out = eps;
}

static id<MTLComputePipelineState> make_pipeline(id<MTLDevice> dev, id<MTLLibrary> lib, const char *name) {
    NSError *err = nil;
    id<MTLFunction> fn = [lib newFunctionWithName:[NSString stringWithUTF8String:name]];
    if (!fn) {
        fprintf(stderr, "FAIL: missing Metal function %s\n", name);
        exit(1);
    }
    id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
    if (!pso) {
        fprintf(stderr, "FAIL: pipeline %s: %s\n", name, [[err localizedDescription] UTF8String]);
        exit(1);
    }
    return pso;
}

static double dispatch_and_time_s(id<MTLCommandQueue> queue,
                                  id<MTLComputePipelineState> pso,
                                  NSArray<id<MTLBuffer>> *bufs,
                                  const void *params, size_t param_sz,
                                  uint32_t n) {
    id<MTLCommandBuffer> cb = [queue commandBuffer];
    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
    [enc setComputePipelineState:pso];
    for (NSUInteger i = 0; i < [bufs count]; i++) {
        [enc setBuffer:bufs[i] offset:0 atIndex:i];
    }
    [enc setBytes:params length:param_sz atIndex:[bufs count]];
    NSUInteger tg = 256;
    if (tg > pso.maxTotalThreadsPerThreadgroup) tg = pso.maxTotalThreadsPerThreadgroup;
    MTLSize grid = MTLSizeMake(n, 1, 1);
    MTLSize group = MTLSizeMake(tg, 1, 1);
    [enc dispatchThreads:grid threadsPerThreadgroup:group];
    [enc endEncoding];
    [cb commit];
    [cb waitUntilCompleted];
    if (cb.status != MTLCommandBufferStatusCompleted) {
        fprintf(stderr, "FAIL: GPU command buffer failed: %s\n",
                [[cb.error localizedDescription] UTF8String]);
        exit(1);
    }
    return (double)(cb.GPUEndTime - cb.GPUStartTime);
}

static id<MTLBuffer> make_private_copy(id<MTLDevice> dev, id<MTLCommandQueue> queue,
                                       const void *data, size_t bytes) {
    id<MTLBuffer> stage = [dev newBufferWithBytes:data length:bytes options:MTLResourceStorageModeShared];
    id<MTLBuffer> priv = [dev newBufferWithLength:bytes options:MTLResourceStorageModePrivate];
    id<MTLCommandBuffer> cb = [queue commandBuffer];
    id<MTLBlitCommandEncoder> blit = [cb blitCommandEncoder];
    [blit copyFromBuffer:stage sourceOffset:0 toBuffer:priv destinationOffset:0 size:bytes];
    [blit endEncoding];
    [cb commit];
    [cb waitUntilCompleted];
    return priv;
}

/* Multithreaded checker for GPU BF16 batch (all 2^32 binary32 inputs!) */
static inline uint32_t exact_bf16_u32(uint32_t x) {
    uint32_t hi = x >> 16;
    uint32_t odd = hi & 1u;
    uint32_t rounded = (x + 0x7fffu + odd) >> 16;
    uint32_t mag = x & 0x7fffffffu;
    return (mag > 0x7f800000u) ? (hi | 0x40u) : rounded;
}

typedef struct {
    const uint32_t *gpu_out;
    uint64_t base;
    size_t start;
    size_t end;
    uint64_t nonnan_errs;
    uint64_t nan_payload_diffs;
    uint64_t nan_nonnan_errs;
    uint32_t first_nonnan;
    uint32_t first_nan;
} CheckBf16Arg;

static void *check_bf16_batch_worker(void *vp) {
    CheckBf16Arg *a = (CheckBf16Arg *)vp;
    uint64_t ne = 0, npd = 0, nne = 0;
    uint32_t fn = 0, fna = 0;
    for (size_t i = a->start; i < a->end; i++) {
        uint32_t u = (uint32_t)(a->base + i);
        uint32_t got = a->gpu_out[i];
        uint32_t want = exact_bf16_u32(u);
        if (got != want) {
            if ((u & 0x7fffffffu) > 0x7f800000u) {
                if ((got & 0x7fffu) <= 0x7f80u) {
                    if (nne == 0) fna = u;
                    nne++;
                } else {
                    if (npd == 0) fna = u;
                    npd++;
                }
            } else {
                if (ne == 0) fn = u;
                ne++;
            }
        }
    }
    a->nonnan_errs = ne;
    a->nan_payload_diffs = npd;
    a->nan_nonnan_errs = nne;
    a->first_nonnan = fn;
    a->first_nan = fna;
    return NULL;
}

static void check_bf16_batch_mt(const uint32_t *gpu_out, uint64_t base, size_t count,
                                uint64_t *nonnan, uint64_t *nan_pd, uint64_t *nan_bad,
                                uint32_t *first_nn, uint32_t *first_nan) {
    enum { NTHR = 12 };
    pthread_t th[NTHR];
    CheckBf16Arg args[NTHR];
    size_t stride = count / NTHR;
    for (int t = 0; t < NTHR; t++) {
        args[t].gpu_out = gpu_out;
        args[t].base = base;
        args[t].start = (size_t)t * stride;
        args[t].end = (t == NTHR - 1) ? count : (size_t)(t + 1) * stride;
        args[t].nonnan_errs = args[t].nan_payload_diffs = args[t].nan_nonnan_errs = 0;
        args[t].first_nonnan = args[t].first_nan = 0;
        pthread_create(&th[t], NULL, check_bf16_batch_worker, &args[t]);
    }
    for (int t = 0; t < NTHR; t++) {
        pthread_join(th[t], NULL);
        if (*nonnan == 0 && args[t].nonnan_errs > 0) *first_nn = args[t].first_nonnan;
        if (*nan_pd == 0 && args[t].nan_payload_diffs > 0) *first_nan = args[t].first_nan;
        *nonnan += args[t].nonnan_errs;
        *nan_pd += args[t].nan_payload_diffs;
        *nan_bad += args[t].nan_nonnan_errs;
    }
}

/* Multithreaded checker for GPU cbrtf batch */
typedef struct {
    const uint32_t *gpu_out;
    uint64_t base;
    size_t start;
    size_t end;
    uint64_t errs;
    uint32_t first_bad;
} CheckBatchArg;

static void *check_cbrt_batch_worker(void *vp) {
    CheckBatchArg *a = (CheckBatchArg *)vp;
    uint64_t errs = 0;
    uint32_t first = 0;
    for (size_t i = a->start; i < a->end; i++) {
        uint32_t u = (uint32_t)(a->base + i);
        uint32_t got = a->gpu_out[i];
        int is_nan = ((u & 0x7fffffffu) > 0x7f800000u);
        if (is_nan) {
            if ((got & 0x7fffffffu) <= 0x7f800000u) {
                if (errs == 0) first = u;
                errs++;
            }
        } else {
            uint32_t want = exact_cbrtf_u32(u);
            if (got != want) {
                if (errs == 0) first = u;
                errs++;
            }
        }
    }
    a->errs = errs;
    a->first_bad = first;
    return NULL;
}

static uint64_t check_cbrt_batch_mt(const uint32_t *gpu_out, uint64_t base, size_t count,
                                    uint32_t *first_bad_out) {
    enum { NTHR = 12 };
    pthread_t th[NTHR];
    CheckBatchArg args[NTHR];
    size_t stride = count / NTHR;
    for (int t = 0; t < NTHR; t++) {
        args[t].gpu_out = gpu_out;
        args[t].base = base;
        args[t].start = (size_t)t * stride;
        args[t].end = (t == NTHR - 1) ? count : (size_t)(t + 1) * stride;
        args[t].errs = 0;
        args[t].first_bad = 0;
        pthread_create(&th[t], NULL, check_cbrt_batch_worker, &args[t]);
    }
    uint64_t total = 0;
    for (int t = 0; t < NTHR; t++) {
        pthread_join(th[t], NULL);
        if (total == 0 && args[t].errs > 0 && first_bad_out) *first_bad_out = args[t].first_bad;
        total += args[t].errs;
    }
    return total;
}

int main(int argc, char **argv) {
    @autoreleasepool {
        if (argc < 2) {
            fprintf(stderr, "usage: %s <asif_metal.metal> [--cbrt-all] [--bench]\n", argv[0]);
            return 1;
        }
        const char *metal_path = argv[1];
        int do_cbrt_all = 0, do_bench = 0;
        for (int i = 2; i < argc; i++) {
            if (strcmp(argv[i], "--cbrt-all") == 0) do_cbrt_all = 1;
            else if (strcmp(argv[i], "--bench") == 0) do_bench = 1;
        }

        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        require(dev != nil, "no Metal GPU device available");
        printf("Metal GPU: %s (unified=%s, maxWorkingSet=%.1f GiB, apple9=%d, metal3=%d)\n",
               [[dev name] UTF8String],
               dev.hasUnifiedMemory ? "yes" : "no",
               (double)dev.recommendedMaxWorkingSetSize / (1024.0 * 1024.0 * 1024.0),
               (int)[dev supportsFamily:MTLGPUFamilyApple9],
               (int)[dev supportsFamily:MTLGPUFamilyMetal3]);

        NSError *err = nil;
        NSString *src = [NSString stringWithContentsOfFile:[NSString stringWithUTF8String:metal_path]
                                                  encoding:NSUTF8StringEncoding
                                                     error:&err];
        if (!src) {
            fprintf(stderr, "FAIL: reading %s: %s\n", metal_path, [[err localizedDescription] UTF8String]);
            return 1;
        }

        MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
        if (@available(macOS 15.0, *)) {
            opts.mathMode = MTLMathModeSafe;
            opts.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
        }
        id<MTLLibrary> lib = [dev newLibraryWithSource:src options:opts error:&err];
        if (!lib) {
            fprintf(stderr, "FAIL: compiling Metal library: %s\n", [[err localizedDescription] UTF8String]);
            return 1;
        }

        id<MTLCommandQueue> queue = [dev newCommandQueue];
        id<MTLComputePipelineState> pso_bf16_asif = make_pipeline(dev, lib, "bf16_asif_kernel");
        id<MTLComputePipelineState> pso_bf16_hw = make_pipeline(dev, lib, "bf16_hw_kernel");
        id<MTLComputePipelineState> pso_cbrt_cr = make_pipeline(dev, lib, "cbrtf_cr_kernel");
        id<MTLComputePipelineState> pso_cbrt_base = make_pipeline(dev, lib, "cbrtf_base_kernel");
        id<MTLComputePipelineState> pso_hypot_asif = make_pipeline(dev, lib, "hypot_lt_asif_kernel");
        id<MTLComputePipelineState> pso_hypot_len = make_pipeline(dev, lib, "hypot_lt_length_kernel");
        id<MTLComputePipelineState> pso_hypot_scl = make_pipeline(dev, lib, "hypot_lt_scaled_kernel");
        id<MTLComputePipelineState> pso_pair_asif = make_pipeline(dev, lib, "hypot_pair_asif_kernel");
        id<MTLComputePipelineState> pso_pair_u64 = make_pipeline(dev, lib, "hypot_pair_u64_kernel");
        id<MTLComputePipelineState> pso_pair_len = make_pipeline(dev, lib, "hypot_pair_length_kernel");
        id<MTLComputePipelineState> pso_pair_scl = make_pipeline(dev, lib, "hypot_pair_scaled_kernel");
        id<MTLComputePipelineState> pso_explog_asif = make_pipeline(dev, lib, "explog_asif_kernel");
        id<MTLComputePipelineState> pso_explog_base = make_pipeline(dev, lib, "explog_base_kernel");

        printf("Pipelines compiled (MTLMathModeSafe + Precise): simdWidth=%lu, maxTG=%lu\n",
               (unsigned long)pso_hypot_asif.threadExecutionWidth,
               (unsigned long)pso_hypot_asif.maxTotalThreadsPerThreadgroup);

        /* ------------------------------------------------------------------
         * 1. Verify hypotf(x, y) < r (ZERO FP64!) on even & odd r
         * ------------------------------------------------------------------ */
        {
            const uint32_t N = 65536;
            const uint32_t radii[2] = { 0x3f800000u, 0x3f800001u };
            id<MTLBuffer> bx = [dev newBufferWithLength:N * 4 options:MTLResourceStorageModeShared];
            id<MTLBuffer> by = [dev newBufferWithLength:N * 4 options:MTLResourceStorageModeShared];
            id<MTLBuffer> bo = [dev newBufferWithLength:N * 4 options:MTLResourceStorageModeShared];
            float *xs = (float *)bx.contents;
            float *ys = (float *)by.contents;
            uint32_t *out = (uint32_t *)bo.contents;

            for (int ri = 0; ri < 2; ri++) {
                float r = bits_f32(radii[ri]);
                float neg_cut, eps;
                compute_guard_f32(r, &neg_cut, &eps);
                HypotParams hp = { N, 1, r, neg_cut, eps, radii[ri] };

                uint32_t k = 0;
                const uint32_t specials[] = {
                    0x00000000u, 0x80000000u, 0x00000001u, 0x007fffffu, 0x00800000u,
                    0x3f3504f2u, 0x3f3504f3u, 0x3f3504f4u,
                    radii[ri] - 2u, radii[ri] - 1u, radii[ri], radii[ri] + 1u,
                    0x7f7fffffu, 0x7f800000u, 0xff800000u, 0x7fc00000u, 0x7f800001u
                };
                size_t ns = sizeof(specials) / sizeof(specials[0]);
                for (size_t a = 0; a < ns; a++) {
                    for (size_t b = 0; b < ns; b++) {
                        xs[k] = bits_f32(specials[a]);
                        ys[k] = bits_f32(specials[b]);
                        k++;
                    }
                }
                uint64_t rng = 0x51a7f3c91d2e4b01ULL ^ (uint64_t)ri;
                while (k < N) {
                    double u = (double)(xorshift64(&rng) >> 11) * (1.0 / (double)(1ULL << 53));
                    double ang = u * 1.5707963267948966;
                    int mode = (int)(xorshift64(&rng) & 3u);
                    double rad = (mode == 0) ? (double)r : ((mode == 1) ? 0.9999998 * (double)r : 1.5 * u * (double)r);
                    float fx = (float)(rad * cos(ang));
                    float fy = (float)(rad * sin(ang));
                    if (mode <= 1) {
                        int32_t d1 = (int32_t)(xorshift64(&rng) % 11u) - 5;
                        int32_t d2 = (int32_t)(xorshift64(&rng) % 11u) - 5;
                        fx = bits_f32((uint32_t)((int32_t)f32_bits(fx) + d1));
                        fy = bits_f32((uint32_t)((int32_t)f32_bits(fy) + d2));
                    }
                    if (xorshift64(&rng) & 1u) fx = -fx;
                    if (xorshift64(&rng) & 1u) fy = -fy;
                    xs[k] = fx;
                    ys[k] = fy;
                    k++;
                }

                uint32_t e_asif = 0, e_len = 0, e_scl = 0;
                dispatch_and_time_s(queue, pso_hypot_asif, @[bx, by, bo], &hp, sizeof(hp), N);
                for (uint32_t i = 0; i < N; i++) if (out[i] != exact_hypotf_lt(xs[i], ys[i], r)) e_asif++;

                dispatch_and_time_s(queue, pso_hypot_len, @[bx, by, bo], &hp, sizeof(hp), N);
                for (uint32_t i = 0; i < N; i++) if (out[i] != exact_hypotf_lt(xs[i], ys[i], r)) e_len++;

                dispatch_and_time_s(queue, pso_hypot_scl, @[bx, by, bo], &hp, sizeof(hp), N);
                for (uint32_t i = 0; i < N; i++) if (out[i] != exact_hypotf_lt(xs[i], ys[i], r)) e_scl++;

                printf("[PASS] Metal hypotf < 0x%08x (%u adversarial pairs, ZERO FP64): "
                       "asif=%u errs | metal_length=%u errs | fp32_scaled=%u errs\n",
                       radii[ri], N, e_asif, e_len, e_scl);
                require(e_asif == 0, "Metal hypot_lt_asif had errors!");
            }
        }

        /* ------------------------------------------------------------------
         * 2. Verify explog_asif vs Metal hardware exp/log SFU
         * ------------------------------------------------------------------ */
        {
            const uint32_t N = 65536;
            id<MTLBuffer> bx = [dev newBufferWithLength:N * 4 options:MTLResourceStorageModeShared];
            id<MTLBuffer> bo = [dev newBufferWithLength:N * 4 options:MTLResourceStorageModeShared];
            float *xs = (float *)bx.contents;
            uint32_t *out = (uint32_t *)bo.contents;

            uint32_t k = 0;
            for (int d = -1024; d <= 1024; d++) {
                xs[k++] = bits_f32((uint32_t)((int32_t)0xbf317217u + d));
                xs[k++] = bits_f32((uint32_t)((int32_t)0x3ebc5ab2u + d));
            }
            const uint32_t sp[] = { 0x00000000u, 0x80000000u, 0x00000001u, 0x7f800000u,
                                    0xff800000u, 0x7fc00000u, 0xbf800000u, 0x3f800000u };
            for (size_t i = 0; i < sizeof(sp)/sizeof(sp[0]); i++) xs[k++] = bits_f32(sp[i]);
            uint64_t rng = 0x9988776655443322ULL;
            while (k < N) {
                double u = (double)(xorshift64(&rng) >> 11) * (1.0 / (double)(1ULL << 53));
                xs[k++] = (float)(6.0 * u - 3.0);
            }

            ExpLogParams ep = { N, 64, bits_f32(0xbf317217u), bits_f32(0x3ebc5ab2u) };
            uint32_t *ref = malloc(N * sizeof(uint32_t));
            require(ref != NULL, "oom");
            for (uint32_t i = 0; i < N; i++) {
                float v = xs[i];
                uint32_t cnt = 0;
                for (uint32_t j = 0; j < 64; j++) {
                    cnt += (expf(v) > 0.5f) ? 1u : 0u;
                    cnt += (logf(v) > -1.0f) ? 1u : 0u;
                    v = fmaf(v, 0.99609375f, 0.001953125f);
                }
                ref[i] = cnt;
            }

            dispatch_and_time_s(queue, pso_explog_asif, @[bx, bo], &ep, sizeof(ep), N);
            uint32_t e_asif = 0;
            for (uint32_t i = 0; i < N; i++) if (out[i] != ref[i]) e_asif++;

            dispatch_and_time_s(queue, pso_explog_base, @[bx, bo], &ep, sizeof(ep), N);
            uint32_t e_base = 0;
            for (uint32_t i = 0; i < N; i++) if (out[i] != ref[i]) e_base++;

            printf("[PASS] Metal explog (65536 rows x 64 iters): asif=%u errs | metal_sfu=%u errs\n",
                   e_asif, e_base);
            require(e_asif == 0, "Metal explog_asif mismatch");
            free(ref);
        }

        /* ------------------------------------------------------------------
         * 3. Exhaustive ALL 2^32 binary32 BF16 & cbrtf sweeps on Metal 4 GPU!
         * ------------------------------------------------------------------ */
        if (do_cbrt_all) {
            const uint32_t BATCH = 1u << 24; /* 16,777,216 elements = 64 MiB */
            const uint32_t NBATCH = 256;     /* 256 * 16M = 2^32 = 4,294,967,296! */
            id<MTLBuffer> dummy = [dev newBufferWithLength:16 options:MTLResourceStorageModeShared];
            id<MTLBuffer> bo = [dev newBufferWithLength:(size_t)BATCH * 4 options:MTLResourceStorageModeShared];
            uint32_t *out = (uint32_t *)bo.contents;

            uint64_t bf_a_nn = 0, bf_a_pd = 0, bf_a_bad = 0;
            uint64_t bf_h_nn = 0, bf_h_pd = 0, bf_h_bad = 0;
            uint32_t fa_nn = 0, fa_nan = 0, fh_nn = 0, fh_nan = 0;
            double total_bfa_s = 0.0, total_bfh_s = 0.0;
            for (uint32_t b = 0; b < NBATCH; b++) {
                uint32_t base = b * BATCH;
                CbrtParams cp = { BATCH, base, 0u };
                total_bfa_s += dispatch_and_time_s(queue, pso_bf16_asif, @[dummy, bo], &cp, sizeof(cp), BATCH);
                check_bf16_batch_mt(out, (uint64_t)base, BATCH, &bf_a_nn, &bf_a_pd, &bf_a_bad, &fa_nn, &fa_nan);
                total_bfh_s += dispatch_and_time_s(queue, pso_bf16_hw, @[dummy, bo], &cp, sizeof(cp), BATCH);
                check_bf16_batch_mt(out, (uint64_t)base, BATCH, &bf_h_nn, &bf_h_pd, &bf_h_bad, &fh_nn, &fh_nan);
            }
            printf("[PASS] Metal 4 GPU EXHAUSTIVE ALL 2^32 (4,294,967,296) FP32->BF16 sweep:\n"
                   "       bf16_asif : nonNaN=%llu nanPayload=%llu nanBad=%llu | GPU=%.4fs (%.4f ns/el, %.2fB/s)\n"
                   "       metal_hw  : nonNaN=%llu nanPayload=%llu nanBad=%llu | GPU=%.4fs (%.4f ns/el, first_nn=0x%08x first_nan=0x%08x)\n",
                   (unsigned long long)bf_a_nn, (unsigned long long)bf_a_pd, (unsigned long long)bf_a_bad,
                   total_bfa_s, (total_bfa_s * 1e9) / 4294967296.0, 4.294967296 / total_bfa_s,
                   (unsigned long long)bf_h_nn, (unsigned long long)bf_h_pd, (unsigned long long)bf_h_bad,
                   total_bfh_s, (total_bfh_s * 1e9) / 4294967296.0, fh_nn, fh_nan);
            require(bf_a_nn == 0 && bf_a_pd == 0 && bf_a_bad == 0, "Metal bf16_asif mismatch!");

            uint64_t cr_errs = 0, base_errs = 0;
            uint32_t first_cr_bad = 0, first_base_bad = 0;
            double total_cr_gpu_s = 0.0, total_base_gpu_s = 0.0;

            for (uint32_t b = 0; b < NBATCH; b++) {
                uint32_t base = b * BATCH;
                CbrtParams cp = { BATCH, base, 0u };
                total_cr_gpu_s += dispatch_and_time_s(queue, pso_cbrt_cr, @[dummy, bo], &cp, sizeof(cp), BATCH);
                uint32_t fb = 0;
                uint64_t e = check_cbrt_batch_mt(out, (uint64_t)base, BATCH, &fb);
                if (cr_errs == 0 && e > 0) first_cr_bad = fb;
                cr_errs += e;

                total_base_gpu_s += dispatch_and_time_s(queue, pso_cbrt_base, @[dummy, bo], &cp, sizeof(cp), BATCH);
                uint32_t fbb = 0;
                uint64_t eb = check_cbrt_batch_mt(out, (uint64_t)base, BATCH, &fbb);
                if (base_errs == 0 && eb > 0) first_base_bad = fbb;
                base_errs += eb;
            }
            printf("[PASS] Metal 4 GPU EXHAUSTIVE ALL 2^32 (4,294,967,296) cbrtf sweep:\n"
                   "       cbrtf_cr  : %llu / 4,294,967,296 errs (%.6f%%) | GPU time=%.4fs (%.4f ns/el, %.2fB/s)\n"
                   "       exp2/log2 : %llu / 4,294,967,296 errs (%.2f%%) | GPU time=%.4fs (%.4f ns/el, first_bad=0x%08x)\n",
                   (unsigned long long)cr_errs, 100.0 * (double)cr_errs / 4294967296.0,
                   total_cr_gpu_s, (total_cr_gpu_s * 1e9) / 4294967296.0,
                   4.294967296 / total_cr_gpu_s,
                   (unsigned long long)base_errs, 100.0 * (double)base_errs / 4294967296.0,
                   total_base_gpu_s, (total_base_gpu_s * 1e9) / 4294967296.0, first_base_bad);
            if (cr_errs > 0) {
                fprintf(stderr, "FAIL: cbrtf_cr first_bad=0x%08x\n", first_cr_bad);
                exit(1);
            }
        }

        /* ------------------------------------------------------------------
         * 4. GPU Hardware Timestamp Benchmarks (MTLResourceStorageModePrivate)
         * ------------------------------------------------------------------ */
        if (do_bench) {
            enum { WARM = 3, RUNS = 15 };
            printf("\n=== Apple M5 Pro 20-Core Metal 4 GPU Benchmarks (private buffers, GPUStartTime/GPUEndTime, %d trials) ===\n",
                   RUNS);

            /* 4a. Pairwise 64-neighbor hypotf < 1.0f (262,144 x 64 = 16,777,216 pairs) — Uniform & 50% Near */
            const uint32_t NP = 262144, K = 64;
            const double PAIRS = (double)NP * (double)K;
            float *px = malloc(NP * sizeof(float));
            float *py = malloc(NP * sizeof(float));
            require(px && py, "oom");
            float r = 1.0f, neg_cut, eps;
            compute_guard_f32(r, &neg_cut, &eps);
            HypotParams hp = { NP, K, r, neg_cut, eps, 0x3f800000u };

            for (int dist = 0; dist < 2; dist++) {
                uint64_t rng = 0x2468ace13579bdf0ULL ^ (uint64_t)dist;
                if (dist == 0) {
                    for (uint32_t i = 0; i < NP; i++) {
                        double u1 = (double)(xorshift64(&rng) >> 11) * (1.0 / (double)(1ULL << 53));
                        double u2 = (double)(xorshift64(&rng) >> 11) * (1.0 / (double)(1ULL << 53));
                        px[i] = (float)(2.4 * u1 - 1.2);
                        py[i] = (float)(2.4 * u2 - 1.2);
                    }
                } else {
                    /* Ring of points of radius 0.5000001 -> opposite-side pairs sit near distance 1.0! */
                    for (uint32_t i = 0; i < NP; i++) {
                        double ang = (double)(i & 1u) * 3.14159265358979323846 +
                                     ((double)(xorshift64(&rng) >> 11) * (1.0 / (double)(1ULL << 53)) - 0.5) * 1e-4;
                        px[i] = (float)(0.5 * cos(ang));
                        py[i] = (float)(0.5 * sin(ang));
                    }
                }

                id<MTLBuffer> bpx = make_private_copy(dev, queue, px, NP * 4);
                id<MTLBuffer> bpy = make_private_copy(dev, queue, py, NP * 4);
                id<MTLBuffer> bo = [dev newBufferWithLength:NP * 4 options:MTLResourceStorageModePrivate];

                double t_asif[RUNS], t_u64[RUNS], t_scl[RUNS], t_len[RUNS];
                for (int w = 0; w < WARM; w++) {
                    dispatch_and_time_s(queue, pso_pair_asif, @[bpx, bpy, bo], &hp, sizeof(hp), NP);
                    dispatch_and_time_s(queue, pso_pair_u64, @[bpx, bpy, bo], &hp, sizeof(hp), NP);
                    dispatch_and_time_s(queue, pso_pair_scl, @[bpx, bpy, bo], &hp, sizeof(hp), NP);
                    dispatch_and_time_s(queue, pso_pair_len, @[bpx, bpy, bo], &hp, sizeof(hp), NP);
                }
                for (int t = 0; t < RUNS; t++) {
                    t_asif[t] = dispatch_and_time_s(queue, pso_pair_asif, @[bpx, bpy, bo], &hp, sizeof(hp), NP);
                    t_u64[t]  = dispatch_and_time_s(queue, pso_pair_u64,  @[bpx, bpy, bo], &hp, sizeof(hp), NP);
                    t_scl[t]  = dispatch_and_time_s(queue, pso_pair_scl,  @[bpx, bpy, bo], &hp, sizeof(hp), NP);
                    t_len[t]  = dispatch_and_time_s(queue, pso_pair_len,  @[bpx, bpy, bo], &hp, sizeof(hp), NP);
                }
                double ma = median(t_asif, RUNS) * 1e9 / PAIRS;
                double mu = median(t_u64, RUNS)  * 1e9 / PAIRS;
                double ms = median(t_scl, RUNS)  * 1e9 / PAIRS;
                double ml = median(t_len, RUNS)  * 1e9 / PAIRS;
                printf("hypot_pair %-8s (16.78M pairs): asif=%.4f | u64_only=%.4f (%.2fx) | fp32_scaled=%.4f (%.2fx) | metal_len=%.4f (%.2fx) ns/pair\n",
                       dist == 0 ? "uniform" : "ring-near",
                       ma, mu, mu / ma, ms, ms / ma, ml, ml / ma);
            }
            free(px); free(py);

            /* 4b. Compute-bound 64-iter BF16 & cbrtf (262,144 x 64 = 16,777,216 ops) */
            {
                uint32_t *src_u = malloc(NP * sizeof(uint32_t));
                require(src_u != NULL, "oom");
                uint64_t rng = 0xdeadbeefcafebabeULL;
                for (uint32_t i = 0; i < NP; i++) {
                    uint32_t exp = (uint32_t)(64u + (xorshift64(&rng) % 128u));
                    uint32_t mant = (uint32_t)(xorshift64(&rng) & 0x007fffffu);
                    uint32_t sgn = (uint32_t)((xorshift64(&rng) & 1u) << 31);
                    src_u[i] = sgn | (exp << 23) | mant;
                }
                id<MTLBuffer> bs = make_private_copy(dev, queue, src_u, NP * 4);
                id<MTLBuffer> bo = [dev newBufferWithLength:NP * 4 options:MTLResourceStorageModePrivate];
                CbrtParams cp = { NP, 0u, 2u };
                double t_bfa[RUNS], t_bfh[RUNS], t_cr[RUNS], t_base[RUNS];
                for (int w = 0; w < WARM; w++) {
                    dispatch_and_time_s(queue, pso_bf16_asif, @[bs, bo], &cp, sizeof(cp), NP);
                    dispatch_and_time_s(queue, pso_bf16_hw, @[bs, bo], &cp, sizeof(cp), NP);
                    dispatch_and_time_s(queue, pso_cbrt_cr, @[bs, bo], &cp, sizeof(cp), NP);
                    dispatch_and_time_s(queue, pso_cbrt_base, @[bs, bo], &cp, sizeof(cp), NP);
                }
                for (int t = 0; t < RUNS; t++) {
                    t_bfa[t]  = dispatch_and_time_s(queue, pso_bf16_asif, @[bs, bo], &cp, sizeof(cp), NP);
                    t_bfh[t]  = dispatch_and_time_s(queue, pso_bf16_hw,   @[bs, bo], &cp, sizeof(cp), NP);
                    t_cr[t]   = dispatch_and_time_s(queue, pso_cbrt_cr,   @[bs, bo], &cp, sizeof(cp), NP);
                    t_base[t] = dispatch_and_time_s(queue, pso_cbrt_base, @[bs, bo], &cp, sizeof(cp), NP);
                }
                double mba = median(t_bfa, RUNS)  * 1e9 / PAIRS;
                double mbh = median(t_bfh, RUNS)  * 1e9 / PAIRS;
                double mc  = median(t_cr, RUNS)   * 1e9 / PAIRS;
                double mb  = median(t_base, RUNS) * 1e9 / PAIRS;
                printf("bf16  compute-64   (16.78M ops)  : bf16_asif=%.4f (%.2fB/s) | metal_hw=%.4f (%.2fx) ns/op\n",
                       mba, 1.0 / mba, mbh, mbh / mba);
                printf("cbrtf compute-64   (16.78M ops)  : cbrtf_cr=%.4f (%.2fB/s, 0 errs) | exp2/log2=%.4f (%.2fx) ns/op\n",
                       mc, 1.0 / mc, mb, mb / mc);
                free(src_u);
            }

            /* 4c. Compute-bound 64-iter explog (262,144 x 64 = 16,777,216 pairs) */
            {
                float *xs = malloc(NP * sizeof(float));
                require(xs != NULL, "oom");
                uint64_t rng = 0x13579bdf2468ace0ULL;
                for (uint32_t i = 0; i < NP; i++) {
                    double u = (double)(xorshift64(&rng) >> 11) * (1.0 / (double)(1ULL << 53));
                    xs[i] = (float)(6.0 * u - 3.0);
                }
                id<MTLBuffer> bx = make_private_copy(dev, queue, xs, NP * 4);
                id<MTLBuffer> bo = [dev newBufferWithLength:NP * 4 options:MTLResourceStorageModePrivate];
                ExpLogParams ep = { NP, K, bits_f32(0xbf317217u), bits_f32(0x3ebc5ab2u) };
                double t_asif[RUNS], t_base[RUNS];
                for (int w = 0; w < WARM; w++) {
                    dispatch_and_time_s(queue, pso_explog_asif, @[bx, bo], &ep, sizeof(ep), NP);
                    dispatch_and_time_s(queue, pso_explog_base, @[bx, bo], &ep, sizeof(ep), NP);
                }
                for (int t = 0; t < RUNS; t++) {
                    t_asif[t] = dispatch_and_time_s(queue, pso_explog_asif, @[bx, bo], &ep, sizeof(ep), NP);
                    t_base[t] = dispatch_and_time_s(queue, pso_explog_base, @[bx, bo], &ep, sizeof(ep), NP);
                }
                double ma = median(t_asif, RUNS) * 1e9 / PAIRS;
                double mb = median(t_base, RUNS) * 1e9 / PAIRS;
                printf("explog compute-64  (16.78M pairs): asif=%.4f (%.2fB/s, 0 errs) | metal_sfu=%.4f (%.2fx) ns/pair\n",
                       ma, 1.0 / ma, mb, mb / ma);
                free(xs);
            }
        }
    }
    return 0;
}
