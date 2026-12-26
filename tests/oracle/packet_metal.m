// Reuse the Metal sweep's shader and math settings with explicit packets.
#include "nan_packet.h"
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <fenv.h>

#if !defined(__aarch64__) || defined(__FAST_MATH__)
#error "requires Apple silicon and strict floating point"
#endif

extern float candidate(unsigned, float);

static const char *const names[] = {
#define FUNCTION(name) #name,
#include "functions.inc"
#undef FUNCTION
};

static void environment(void) {
  uint64_t fpcr;
  __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
  packet_check(fegetround() == FE_TONEAREST && !(fpcr & 0x01c09f03u),
               "requires nearest-even, gradual underflow and masked traps");
}

static uint32_t cpu_word(unsigned f, uint32_t x) {
  float v;
  memcpy(&v, &x, sizeof v);
  float result = candidate(f, v);
  uint32_t word;
  memcpy(&word, &result, sizeof word);
  return word;
}

static id<MTLCommandQueue> queue;
static id<MTLComputePipelineState> pipeline;
static id<MTLBuffer> input, result, sfu;

static void metal_log(const uint32_t *x, uint32_t *y, unsigned n) {
  @autoreleasepool {
    unsigned f = 10;
    size_t bytes = n * sizeof(uint32_t);
    packet_check(n <= PacketWords, "launch capacity");
    memcpy(input.contents, x, bytes);
    memset(result.contents, 0xff, bytes);
    id<MTLCommandBuffer> command = [queue commandBuffer];
    id<MTLComputeCommandEncoder> enc = [command computeCommandEncoder];
    packet_check(command && enc, "command encoder");
    [enc setComputePipelineState:pipeline];
    [enc setBuffer:input offset:0 atIndex:0];
    [enc setBuffer:result offset:0 atIndex:1];
    [enc setBuffer:sfu offset:0 atIndex:2];
    [enc setBytes:&f length:sizeof f atIndex:3];
    [enc setBytes:&n length:sizeof n atIndex:4];
    [enc dispatchThreads:MTLSizeMake(n, 1, 1)
        threadsPerThreadgroup:MTLSizeMake(pipeline.threadExecutionWidth, 1, 1)];
    [enc endEncoding];
    [command commit];
    [command waitUntilCompleted];
    packet_check(command.status == MTLCommandBufferStatusCompleted,
                 "incomplete Metal dispatch");
    packet_check(!memcmp(input.contents, x, bytes), "Metal input changed");
    memcpy(y, result.contents, bytes);
  }
}

int main(void) {
  @autoreleasepool {
    environment();
    packet_check(!strcmp(names[10], "logf"), "function order");
    id<MTLDevice> gpu = MTLCreateSystemDefaultDevice();
    NSError *error = nil;
    NSString *source = [NSString
        stringWithContentsOfFile:@"kernels/metal/asif_math_core_cr.metal"
                        encoding:NSUTF8StringEncoding
                           error:&error];
    packet_check(gpu && source, "device or shader");
    MTLCompileOptions *options = [MTLCompileOptions new];
    options.mathMode = MTLMathModeSafe;
    options.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
    id<MTLLibrary> library = [gpu newLibraryWithSource:source
                                               options:options
                                                 error:&error];
    id<MTLFunction> fn = [library newFunctionWithName:@"k_math_core_eval"];
    packet_check(fn != nil, "shader entry");
    pipeline = [gpu newComputePipelineStateWithFunction:fn error:&error];
    queue = [gpu newCommandQueue];
    size_t bytes = PacketWords * sizeof(uint32_t);
    input = [gpu newBufferWithLength:bytes
                             options:MTLResourceStorageModeShared];
    result = [gpu newBufferWithLength:bytes
                              options:MTLResourceStorageModeShared];
    sfu = [gpu newBufferWithLength:bytes options:MTLResourceStorageModePrivate];
    packet_check(pipeline && queue && input && result && sfu, "Metal setup");
    printf("device %s\n", gpu.name.UTF8String);
    packet_run(AppleLog, metal_log, cpu_word);
    environment();
    puts("complete");
    return ferror(stdout) || fflush(stdout);
  }
}
