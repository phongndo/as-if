// Run the shipping Metal evaluation kernel against the same per-word data
// as the CPU. Expected words are never uploaded to the GPU.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include "vectors.h"

static id<MTLCommandQueue> queue;
static id<MTLComputePipelineState> pipeline;
static id<MTLBuffer> source, result, scratch;

static int run(unsigned fid, unsigned n) {
  @autoreleasepool {
    memcpy(source.contents, inputs, n * sizeof(uint32_t));
    memcpy(result.contents, outputs, n * sizeof(uint32_t));
    id<MTLCommandBuffer> command = [queue commandBuffer];
    id<MTLComputeCommandEncoder> enc = [command computeCommandEncoder];
    if (!command || !enc)
      return 1;
    [enc setComputePipelineState:pipeline];
    [enc setBuffer:source offset:0 atIndex:0];
    [enc setBuffer:result offset:0 atIndex:1];
    [enc setBuffer:scratch offset:0 atIndex:2];
    [enc setBytes:&fid length:sizeof(fid) atIndex:3];
    [enc setBytes:&n length:sizeof(n) atIndex:4];
    [enc dispatchThreads:MTLSizeMake(n, 1, 1)
        threadsPerThreadgroup:MTLSizeMake(pipeline.threadExecutionWidth, 1, 1)];
    [enc endEncoding];
    [command commit];
    [command waitUntilCompleted];
    if (command.status != MTLCommandBufferStatusCompleted) {
      NSLog(@"command failed at %s: %@", names[fid], command.error);
      return 1;
    }
    memcpy(outputs, result.contents, n * sizeof(uint32_t));
    return 0;
  }
}

int main(void) {
  @autoreleasepool {
    id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
    if (!dev)
      return 2;
    printf("Metal device=%s\n", dev.name.UTF8String);
    NSError *err = nil;
    NSString *path = @"kernels/metal/asif_math_core_cr.metal";
    NSString *src = [NSString stringWithContentsOfFile:path
                                             encoding:NSUTF8StringEncoding
                                                error:&err];
    if (!src) {
      NSLog(@"%@", err);
      return 2;
    }
    MTLCompileOptions *opts = [MTLCompileOptions new];
    opts.mathMode = MTLMathModeSafe;
    opts.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
    id<MTLLibrary> lib = [dev newLibraryWithSource:src options:opts error:&err];
    id<MTLFunction> fn = [lib newFunctionWithName:@"k_math_core_eval"];
    if (fn)
      pipeline = [dev newComputePipelineStateWithFunction:fn error:&err];
    if (!pipeline) {
      NSLog(@"%@", err);
      return 2;
    }
    queue = [dev newCommandQueue];
    source = [dev newBufferWithLength:sizeof(inputs) options:MTLResourceStorageModeShared];
    result = [dev newBufferWithLength:sizeof(outputs) options:MTLResourceStorageModeShared];
    scratch = [dev newBufferWithLength:sizeof(outputs) options:MTLResourceStorageModePrivate];
    if (!queue || !source || !result || !scratch)
      return 2;
    return run_vectors(run);
  }
}
