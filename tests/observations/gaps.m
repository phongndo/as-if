// Every finite nonpositive binary32 word appears exactly once per layout
// paired with fourteen other nonpositives and the explicit last peak +0.
// The host reads back every result, including the unchanged reference.
#include "gaps.h"
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <string.h>

#if !defined(__APPLE__) || !defined(__aarch64__) || defined(__FAST_MATH__)
#error "requires Apple silicon and strict floating point"
#endif
_Static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__ &&
                   sizeof(unsigned) == 4,
               "requires little-endian 32-bit words");

static id<MTLDevice> device;
static id<MTLCommandQueue> queue;
typedef id<MTLBuffer> Buffer;
typedef id<MTLComputePipelineState> Pipeline;
static Pipeline weights, flash, winner;

static id<MTLLibrary> compile(NSString *path, MTLCompileOptions *options) {
  NSError *error = nil;
  NSString *s = [NSString stringWithContentsOfFile:path
                                          encoding:NSUTF8StringEncoding
                                             error:&error];
  if (!s)
    NSLog(@"%@", error);
  gap_check(s.length > 0, "missing Metal source");
  id<MTLLibrary> lib = [device newLibraryWithSource:s
                                            options:options
                                              error:&error];
  if (!lib)
    NSLog(@"%@", error);
  gap_check(lib != nil, "Metal library");
  return lib;
}

static Pipeline pipeline(id<MTLLibrary> lib, NSString *name) {
  NSError *error = nil;
  id<MTLFunction> entry = [lib newFunctionWithName:name];
  gap_check(entry != nil, "kernel entry");
  Pipeline p = [device newComputePipelineStateWithFunction:entry error:&error];
  if (!p)
    NSLog(@"%@", error);
  gap_check(p && p.maxTotalThreadsPerThreadgroup >= 16, "compute pipeline");
  return p;
}

static Buffer buffer(size_t count) {
  Buffer b = [device newBufferWithLength:(count + 16) * sizeof(uint32_t)
                                 options:MTLResourceStorageModeShared];
  gap_check(b != nil, "allocation");
  return b;
}

static void clear(Buffer b) { memset(b.contents, 0xff, b.length); }

static const uint32_t *readback(Buffer b) {
  const uint32_t *p = b.contents;
  for (size_t n = b.length / 4, i = n - 16; i < n; ++i)
    gap_check(p[i] == UINT32_MAX, "write past buffer");
  return p;
}

static void dispatch(id<MTLCommandBuffer> cmd, Pipeline p, Buffer src,
                     Buffer dst, unsigned rows, const unsigned *params,
                     size_t size) {
  id<MTLComputeCommandEncoder> e = [cmd computeCommandEncoder];
  gap_check(e != nil, "command encoder");
  [e setComputePipelineState:p];
  [e setBuffer:src offset:0 atIndex:0];
  [e setBuffer:dst offset:0 atIndex:1];
  if (params)
    [e setBytes:params length:size atIndex:2];
  if (p == weights) {
    [e dispatchThreads:MTLSizeMake(rows * 16, 1, 1)
        threadsPerThreadgroup:MTLSizeMake(p.threadExecutionWidth, 1, 1)];
  } else {
    [e dispatchThreadgroups:MTLSizeMake(rows, 1, 1)
        threadsPerThreadgroup:MTLSizeMake(16, 1, 1)];
  }
  [e endEncoding];
}

static void finish(id<MTLCommandBuffer> cmd) {
  [cmd commit];
  [cmd waitUntilCompleted];
  if (cmd.status != MTLCommandBufferStatusCompleted)
    NSLog(@"%@", cmd.error);
  gap_check(cmd && cmd.status == MTLCommandBufferStatusCompleted,
            "GPU command");
}

static unsigned probe(unsigned gap) {
  Buffer src = buffer(16), dst = buffer(32);
  uint32_t *x = src.contents;
  for (unsigned i = 0; i < 16; ++i)
    x[i] = i == 15 ? 0 : 0x80000000u | gap;
  clear(dst);
  id<MTLCommandBuffer> cmd = [queue commandBuffer];
  dispatch(cmd, weights, src, dst, 1, NULL, 0);
  finish(cmd);
  const uint32_t *y = readback(dst);
  for (unsigned i = 0; i < 15; ++i)
    gap_check(y[i * 2] == (0x80000000u | gap) && y[i * 2 + 1] == y[1],
              "calibration echo or replicate");
  gap_check(y[30] == 0 && y[31] == GapOne && y[1] < GapDomain,
            "calibration control");
  printf("probe %08x %08x\n", gap, y[1]);
  return y[1];
}

// A proposal only. The second phase records the complete observed classes
// and tests the proposal at every finite magnitude, without monotonicity.
static unsigned calibrate(void) {
  unsigned lo = 0, hi = GapDomain;
  gap_check(probe(lo) == GapOne && probe(hi) == 0, "exponential endpoints");
  while (hi - lo > 1) {
    unsigned mid = lo + (hi - lo) / 2;
    if (probe(mid) == GapOne)
      lo = mid;
    else
      hi = mid;
  }
  return lo;
}

static void sweep(unsigned strided, unsigned cut) {
  GapSweep s = gap_start(strided);
  unsigned params[4] = {GapBatch, 16, 16, 16};
  Buffer src = buffer(GapBatch * 16), out = buffer(GapBatch * 16);
  Buffer exp = buffer(GapBatch * 32), arg = buffer(GapBatch * 2);
  printf("begin %u\n", strided);
  for (unsigned base = 0; base < GapRows; base += GapBatch) {
    @autoreleasepool {
      uint32_t *x = src.contents;
      clear(exp);
      clear(out);
      clear(arg);
      for (unsigned r = 0; r < GapBatch; ++r) {
        unsigned g = strided ? base + r : (base + r) * 15;
        for (unsigned k = 0; k < 15; ++k) {
          x[16 * r + k] = 0x80000000u | g;
          g += strided ? GapRows : 1;
        }
        x[16 * r + 15] = 0;
      }
      id<MTLCommandBuffer> cmd = [queue commandBuffer];
      dispatch(cmd, flash, src, out, GapBatch, params, sizeof(params));
      dispatch(cmd, weights, src, exp, GapBatch, NULL, 0);
      dispatch(cmd, winner, src, arg, GapBatch, &cut, sizeof(cut));
      finish(cmd);
      const uint32_t *e = readback(exp), *f = readback(out), *a = readback(arg);
      for (unsigned r = 0; r < GapBatch; ++r)
        gap_row(&s, base + r, x + 16 * r, e + 32 * r, f + 16 * r, a + 2 * r);
    }
  }
  gap_finish(&s);
}

int main(void) {
  @autoreleasepool {
    device = MTLCreateSystemDefaultDevice();
    queue = [device newCommandQueue];
    gap_check(device && queue, "no Metal device");
    MTLCompileOptions *options = [MTLCompileOptions new];
    options.languageVersion = MTLLanguageVersion3_2;
    options.mathMode = MTLMathModeSafe;
    options.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
    id<MTLLibrary> diag = compile(@"tests/observations/gaps.metal", options);
    id<MTLLibrary> ref = compile(@"kernels/metal/asif_llm.metal", options);
    weights = pipeline(diag, @"gap_exp");
    winner = pipeline(diag, @"gap_winner");
    flash = pipeline(ref, @"softmax_flash_std_kernel");
    gap_check(winner.threadExecutionWidth >= 16, "split SIMD group");
    gap_check(options.mathMode == MTLMathModeSafe &&
                  options.mathFloatingPointFunctions ==
                      MTLMathFloatingPointFunctionsPrecise,
              "math options");
    printf("device %s\n", device.name.UTF8String);
    printf("mode %lu safe precise %lu %lu %lu\n",
           (unsigned long)options.languageVersion,
           (unsigned long)weights.threadExecutionWidth,
           (unsigned long)winner.threadExecutionWidth,
           (unsigned long)flash.threadExecutionWidth);
    unsigned cut = calibrate();
    printf("cut %08x\n", cut);
    sweep(0, cut);
    sweep(1, cut);
    gap_check(fflush(stdout) == 0 && !ferror(stdout), "report");
  }
}
