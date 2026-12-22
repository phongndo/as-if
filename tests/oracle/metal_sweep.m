// Run every Metal math function on all 2^32 inputs and digest the results.
//
// The GPU writes result words and the CPU hashes them, in the manner of
// neon_sweep.c. ports_record.py requires the digests of the ledger-checked
// x86-64 scalar core. No expected word is uploaded or needed here.
//
// use: metal_sweep [FUNCTION [WORD]]
// With WORD, one low result bit is flipped before hashing.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <inttypes.h>
#include <stdatomic.h>

static const char *const names[] = {
#define FUNCTION(name) #name,
#include "functions.inc"
#undef FUNCTION
};
enum { Count = sizeof names / sizeof *names, Bits = 24, Block = 1 << Bits };
enum { Slices = 64, Slice = Block / Slices };

static uint64_t mix(uint64_t z) {
  z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9u;
  z = (z ^ z >> 27) * 0x94d049bb133111ebu;
  return z ^ z >> 31;
}

int main(int argc, char **argv) {
  @autoreleasepool {
    char *end = NULL;
    BOOL plant = argc == 3;
    uint32_t planted = plant ? (uint32_t)strtoul(argv[2], &end, 16) : 0;
    if (argc > 3 || (plant && *end))
      return 2;
    id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
    NSError *err = nil;
    NSString *src =
        [NSString stringWithContentsOfFile:@"kernels/metal/asif_math_core_cr.metal"
                                  encoding:NSUTF8StringEncoding
                                     error:&err];
    if (!dev || !src) {
      NSLog(@"no device or source: %@", err);
      return 2;
    }
    MTLCompileOptions *opts = [MTLCompileOptions new];
    opts.mathMode = MTLMathModeSafe;
    opts.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
    id<MTLLibrary> lib = [dev newLibraryWithSource:src options:opts error:&err];
    id<MTLFunction> fn = [lib newFunctionWithName:@"k_math_core_eval"];
    id<MTLComputePipelineState> pipe =
        fn ? [dev newComputePipelineStateWithFunction:fn error:&err] : nil;
    id<MTLCommandQueue> queue = [dev newCommandQueue];
    const size_t bytes = (size_t)Block * 4;
    id<MTLBuffer> in = [dev newBufferWithLength:bytes options:MTLResourceStorageModeShared];
    id<MTLBuffer> out = [dev newBufferWithLength:bytes options:MTLResourceStorageModeShared];
    id<MTLBuffer> scratch = [dev newBufferWithLength:bytes
                                             options:MTLResourceStorageModePrivate];
    if (!pipe || !queue || !in || !out || !scratch) {
      NSLog(@"setup failed: %@", err);
      return 2;
    }
    fprintf(stderr, "Metal device=%s macOS=%s\n", dev.name.UTF8String,
            NSProcessInfo.processInfo.operatingSystemVersionString.UTF8String);
    uint32_t *input = in.contents, *result = out.contents;
    dispatch_queue_t cpus = dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0);
    int ran = 0;
    for (uint32_t f = 0; f < Count; f++) {
      if (argc > 1 && strcmp(argv[1], names[f]))
        continue;
      _Atomic uint64_t digest = 0, inputs = 0, *sum = &digest, *seen = &inputs;
      for (uint32_t block = 0; block < 1u << (32 - Bits); block++) {
        @autoreleasepool {
          const uint32_t base = block << Bits;
          // Poison each result with a signaling NaN, which no function returns
          // and which the digest does not merge with quiet NaNs.
          dispatch_apply(Slices, cpus, ^(size_t s) {
            for (uint32_t i = (uint32_t)s * Slice; i < (s + 1) * Slice; i++) {
              input[i] = base + i;
              result[i] = 0x7f800001u | (i & 0x3fffff);
            }
          });
          id<MTLCommandBuffer> command = [queue commandBuffer];
          id<MTLComputeCommandEncoder> enc = [command computeCommandEncoder];
          uint32_t n = Block;
          [enc setComputePipelineState:pipe];
          [enc setBuffer:in offset:0 atIndex:0];
          [enc setBuffer:out offset:0 atIndex:1];
          [enc setBuffer:scratch offset:0 atIndex:2];
          [enc setBytes:&f length:sizeof f atIndex:3];
          [enc setBytes:&n length:sizeof n atIndex:4];
          [enc dispatchThreads:MTLSizeMake(Block, 1, 1)
              threadsPerThreadgroup:MTLSizeMake(pipe.threadExecutionWidth, 1, 1)];
          [enc endEncoding];
          [command commit];
          [command waitUntilCompleted];
          if (command.status != MTLCommandBufferStatusCompleted) {
            NSLog(@"command failed at %s %08x: %@", names[f], base, command.error);
            return 1;
          }
          if (plant && planted >> Bits == block)
            result[planted & (Block - 1)] ^= 1;
          dispatch_apply(Slices, cpus, ^(size_t s) {
            uint64_t part = 0, count = 0;
            for (uint32_t i = (uint32_t)s * Slice; i < (s + 1) * Slice; i++, count++) {
              uint32_t w = result[i];
              if ((w & 0x7fffffff) >= 0x7fc00000)
                w = 0x7fc00000;
              part += mix((uint64_t)input[i] << 32 | w);
            }
            atomic_fetch_add(sum, part);
            atomic_fetch_add(seen, count);
          });
        }
      }
      printf("%s inputs=%" PRIu64 " scalar=%016" PRIx64 "\n", names[f], inputs, digest);
      fflush(stdout);
      ran++;
    }
    return !ran;
  }
}
