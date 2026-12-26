// Host for apple.py. Only stimuli, never oracle words, enter this process.
#include "kernels/aarch64/math_core_neon.h"
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <fenv.h>
#include <float.h>
#include <stdio.h>
#include <stdlib.h>

#if !defined(__APPLE__) || !defined(__aarch64__) || defined(__FAST_MATH__)
#error "requires Apple silicon and strict floating point"
#endif
_Static_assert(FLT_MANT_DIG == 24 && FLT_RADIX == 2 && sizeof(float) == 4 &&
                   FLT_EVAL_METHOD == 0 &&
                   __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__,
               "requires little-endian binary32");

enum { Width = 16, Trace = 70, Batch = 1 << 18, Domain = 1 << 23 };
static NSString *directory;
static id<MTLDevice> gpu;
static id<MTLCommandQueue> queue;

static void need(int ok, const char *message) {
  if (!ok) {
    fprintf(stderr, "apple softmax: %s\n", message);
    exit(2);
  }
}

static unsigned fpcr(void) {
  uint64_t v;
  __asm__ volatile("mrs %0, fpcr" : "=r"(v));
  need(fegetround() == FE_TONEAREST && !(v & 0x01c09f03u),
       "requires RN, no FP32 flush, disabled traps and ordinary IEEE handling");
  return (unsigned)v;
}

static unsigned fpsr(void) {
  uint64_t v;
  __asm__ volatile("mrs %0, fpsr" : "=r"(v));
  return (unsigned)v;
}

static void store(uint32_t *dst, float32x4_t v) {
  vst1q_u32(dst, vreinterpretq_u32_f32(v));
}

static float32x4_t load4(const uint32_t *p) {
  return vreinterpretq_f32_u32(vld1q_u32(p));
}

static unsigned first(const uint32_t *p) {
  unsigned best = 0;
  for (unsigned i = 1; i < Width; ++i)
    if (asif_mc_u2f(p[i]) > asif_mc_u2f(p[best]))
      best = i;
  return best;
}

static void neonRow(unsigned row, const uint32_t *x, uint32_t *y) {
  y[0] = row;
  y[1] = x[first(x)];
  float32x4_t peak = vdupq_n_f32(asif_mc_u2f(y[1]));
  float s[Width];
  for (unsigned i = 0; i < Width; i += 4) {
    float32x4_t z = vsubq_f32(load4(x + i), peak);
    // Includes the scalar slow lanes selected inside the repository code.
    float32x4_t w = as_if_expf_neon(z);
    store(y + 2 + i, z);
    store(y + 18 + i, w);
    vst1q_f32(s + i, w);
  }
  for (int step = 8; step; step >>= 1)
    for (int i = 0; i < step; ++i)
      s[i] += s[i + step];
  float32x4_t d = vdupq_n_f32(s[0]);
  float32x4_t r = vdivq_f32(vdupq_n_f32(1.0f), d);
  y[34] = asif_mc_f2u(s[0]);
  y[35] = asif_mc_f2u(vgetq_lane_f32(r, 0));
  for (unsigned i = 0; i < Width; i += 4) {
    float32x4_t w = load4(y + 18 + i);
    store(y + 36 + i, vdivq_f32(w, d));
    store(y + 52 + i, vmulq_f32(w, r));
  }
  y[68] = first(y + 36);
  y[69] = first(y + 52);
}

static void neonDivide(unsigned count, const uint32_t *x, uint32_t *y) {
  need(count % 4 == 0, "incomplete NEON denominator batch");
  float32x4_t one = vdupq_n_f32(1.0f), w = vdupq_n_f32(asif_mc_u2f(0x3f7fffff));
  for (unsigned i = 0; i < count; i += 4) {
    float32x4_t d = load4(x + i), r = vdivq_f32(one, d);
    uint32x4x4_t values;
    values.val[0] = vreinterpretq_u32_f32(d);
    values.val[1] = vreinterpretq_u32_f32(r);
    values.val[2] = vreinterpretq_u32_f32(vdivq_f32(w, d));
    values.val[3] = vreinterpretq_u32_f32(vmulq_f32(w, r));
    vst4q_u32(y + 4 * i, values);
  }
}

static NSString *source(NSString *path) {
  NSError *error = nil;
  NSString *s = [NSString stringWithContentsOfFile:path
                                          encoding:NSUTF8StringEncoding
                                             error:&error];
  if (!s)
    NSLog(@"%@", error);
  need(s.length != 0, "missing shader source");
  return s;
}

static id<MTLLibrary> library(NSString *text, MTLCompileOptions *options) {
  NSError *error = nil;
  id<MTLLibrary> lib = [gpu newLibraryWithSource:text
                                         options:options
                                           error:&error];
  if (!lib)
    NSLog(@"%@", error);
  need(lib != nil, "shader compilation failed");
  return lib;
}

static id<MTLComputePipelineState> pipeline(id<MTLLibrary> lib,
                                            NSString *name) {
  id<MTLFunction> fn = [lib newFunctionWithName:name];
  need(fn != nil, "missing kernel entry");
  NSError *error = nil;
  id<MTLComputePipelineState> p =
      [gpu newComputePipelineStateWithFunction:fn error:&error];
  if (!p)
    NSLog(@"%@", error);
  need(p != nil, "pipeline creation failed");
  return p;
}

// Only Flash uses one whole threadgroup per row. The diagnostic kernels
// consume exactly one thread per row or denominator.
static void dispatch(id<MTLComputePipelineState> p, const uint32_t *in,
                     size_t ni, uint32_t *out, size_t no, unsigned count,
                     const uint32_t *params, size_t size, int flash) {
  @autoreleasepool {
    size_t n = no * sizeof(*out);
    id<MTLBuffer> src = [gpu newBufferWithBytes:in
                                         length:ni * sizeof(*in)
                                        options:MTLResourceStorageModeShared];
    id<MTLBuffer> dst = [gpu newBufferWithLength:n + 64
                                         options:MTLResourceStorageModeShared];
    need(src && dst, "buffer allocation");
    memset(dst.contents, 0xff, n + 64);
    id<MTLCommandBuffer> command = [queue commandBuffer];
    id<MTLComputeCommandEncoder> encoder = [command computeCommandEncoder];
    need(command && encoder, "encoder creation");
    [encoder setComputePipelineState:p];
    [encoder setBuffer:src offset:0 atIndex:0];
    [encoder setBuffer:dst offset:0 atIndex:1];
    if (params)
      [encoder setBytes:params length:size atIndex:2];
    MTLSize grid = MTLSizeMake(count, 1, 1);
    if (flash) {
      need(p.maxTotalThreadsPerThreadgroup >= Width,
           "insufficient group width");
      [encoder dispatchThreadgroups:grid
              threadsPerThreadgroup:MTLSizeMake(Width, 1, 1)];
    } else {
      [encoder dispatchThreads:grid
          threadsPerThreadgroup:MTLSizeMake(p.threadExecutionWidth, 1, 1)];
    }
    [encoder endEncoding];
    [command commit];
    [command waitUntilCompleted];
    if (command.status != MTLCommandBufferStatusCompleted)
      NSLog(@"%@", command.error);
    need(command.status == MTLCommandBufferStatusCompleted,
         "GPU execution failed");
    need(!memcmp(src.contents, in, ni * sizeof(*in)), "GPU changed input");
    const uint32_t *words = dst.contents;
    for (size_t i = 0; i < no; ++i)
      need(words[i] != UINT32_MAX, "unwritten GPU output");
    for (size_t i = no; i < no + 16; ++i)
      need(words[i] == UINT32_MAX, "GPU overwrote output guard");
    memcpy(out, words, n);
  }
}

static NSString *file(NSString *name) {
  return [directory stringByAppendingPathComponent:name];
}

static void save(NSString *name, const uint32_t *words, size_t count) {
  NSData *data = [NSData dataWithBytes:words length:count * sizeof(*words)];
  need([data writeToFile:file(name) atomically:YES], "output write");
}

static void denominators(id<MTLComputePipelineState> divide) {
  NSData *edges = [NSData dataWithContentsOfFile:file(@"edges.bin")];
  need(edges.length && edges.length % 16 == 0 && edges.length <= Batch * 4,
       "edge size");
  uint32_t *in = malloc(Batch * 4), *out = malloc(Batch * 16);
  need(in && out, "denominator buffers");
  FILE *cpu = fopen([file(@"neon.raw") fileSystemRepresentation], "wb");
  FILE *metal = fopen([file(@"metal.raw") fileSystemRepresentation], "wb");
  need(cpu && metal, "denominator streams");
  for (unsigned base = 0; base <= Domain; base += Batch) {
    unsigned n = Batch;
    if (base == Domain) {
      n = (unsigned)(edges.length / 4);
      memcpy(in, edges.bytes, edges.length);
    } else {
      for (unsigned i = 0; i < n; ++i)
        in[i] = 0x3f800000u + base + i;
    }
    memset(out, 0xff, 16 * n);
    neonDivide(n, in, out);
    if (base == Domain)
      save(@"neon.edges", out, 4 * n);
    else
      need(fwrite(out, 16, n, cpu) == n, "NEON denominator write");
    dispatch(divide, in, n, out, 4 * n, n, NULL, 0, 0);
    if (base == Domain)
      save(@"metal.edges", out, 4 * n);
    else
      need(fwrite(out, 16, n, metal) == n, "Metal denominator write");
  }
  need(fclose(cpu) == 0 && fclose(metal) == 0, "denominator close");
  free(out);
  free(in);
}

int main(int argc, const char **argv) {
  @autoreleasepool {
    need(argc == 3, "usage: apple-softmax apple.metal output-directory");
    directory = [NSString stringWithUTF8String:argv[2]];
    gpu = MTLCreateSystemDefaultDevice();
    queue = [gpu newCommandQueue];
    need(gpu && queue, "no Metal device");
    MTLCompileOptions *opts = [MTLCompileOptions new];
    opts.languageVersion = MTLLanguageVersion3_2;
    opts.mathMode = MTLMathModeSafe;
    opts.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
    NSString *extra = source([NSString stringWithUTF8String:argv[1]]);
    NSString *core = source(@"kernels/metal/asif_math_core_cr.metal");
    id<MTLLibrary> traceLib =
        library([core stringByAppendingFormat:@"\n%@", extra], opts);
    id<MTLLibrary> flashLib =
        library(source(@"kernels/metal/asif_llm.metal"), opts);
    id<MTLComputePipelineState> traced = pipeline(traceLib, @"observation_row");
    id<MTLComputePipelineState> divide =
        pipeline(traceLib, @"observation_divide");
    id<MTLComputePipelineState> flash =
        pipeline(flashLib, @"softmax_flash_std_kernel");

    NSData *input = [NSData dataWithContentsOfFile:file(@"rows.bin")];
    need(input.length && input.length % (Width * 4) == 0 &&
             input.length < (1u << 24),
         "row size");
    unsigned count = (unsigned)(input.length / (Width * 4));
    unsigned before = fpcr(), flags0 = fpsr();
    const uint32_t *rows = input.bytes;
    uint32_t *out = malloc(count * Trace * 4);
    need(out != NULL, "trace allocation");
    memset(out, 0xff, count * Trace * 4);
    for (unsigned i = 0; i < count; ++i)
      neonRow(i, rows + i * Width, out + i * Trace);
    save(@"neon.rows", out, count * Trace);
    for (uint32_t k = 0; k <= 1; ++k) {
      dispatch(traced, rows, count * Width, out, count * Trace, count, &k,
               sizeof k, 0);
      save(k ? @"builtin.rows" : @"metal.rows", out, count * Trace);
    }
    uint32_t params[4] = {count, Width, Width, Width};
    dispatch(flash, rows, count * Width, out, count * Width, count, params,
             sizeof params, 1);
    save(@"flash.rows", out, count * Width);
    free(out);
    denominators(divide);
    unsigned after = fpcr(), flags1 = fpsr();
    need(before == after, "CPU FPCR changed");
    NSDictionary *metadata = @{
      @"gpu" : gpu.name,
      @"fpcr_before" : @(before),
      @"fpcr_after" : @(after),
      @"fpsr_before" : @(flags0),
      @"fpsr_after" : @(flags1),
      @"math_safe" : (opts.mathMode == MTLMathModeSafe ? @YES : @NO),
      @"functions_precise" : (opts.mathFloatingPointFunctions ==
                                      MTLMathFloatingPointFunctionsPrecise
                                  ? @YES
                                  : @NO),
      @"language_version" : @(opts.languageVersion),
      @"widths" : @[
        @(traced.threadExecutionWidth), @(divide.threadExecutionWidth),
        @(flash.threadExecutionWidth)
      ],
      @"rows" : @(count),
      @"batch" : @(Batch),
      @"denominators" : @(Domain)
    };
    NSData *json = [NSJSONSerialization dataWithJSONObject:metadata
                                                   options:0
                                                     error:NULL];
    need([json writeToFile:file(@"device.json") atomically:YES],
         "device record");
  }
}
