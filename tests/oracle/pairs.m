// Run the Metal scale helper against the same per-word data
// as the CPU. Expected words are never uploaded to the GPU.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include "read_pairs.h"

static NSString *const program =
    @"\nkernel void probe_scale(device const uint *a [[buffer(0)]],"
     " device uint *out [[buffer(1)]], uint i [[thread_position_in_grid]]) {"
     " AsIfDF v = { asif_mc_u2f(a[3*i]), asif_mc_u2f(a[3*i+1]) };"
     " out[i] = asif_mc_f2u(asif_mc_scale_df_pow2(v, as_type<int>(a[3*i+2])));"
     "}\n";

static id<MTLCommandQueue> queue;
static id<MTLComputePipelineState> pipeline;
static id<MTLBuffer> source, result;

static int run(unsigned n) {
  @autoreleasepool {
    memcpy(source.contents, operands, n * sizeof(operands[0]));
    id<MTLCommandBuffer> command = [queue commandBuffer];
    id<MTLComputeCommandEncoder> enc = [command computeCommandEncoder];
    if (!command || !enc)
      return 1;
    [enc setComputePipelineState:pipeline];
    [enc setBuffer:source offset:0 atIndex:0];
    [enc setBuffer:result offset:0 atIndex:1];
    [enc dispatchThreads:MTLSizeMake(n, 1, 1)
        threadsPerThreadgroup:MTLSizeMake(pipeline.threadExecutionWidth, 1, 1)];
    [enc endEncoding];
    [command commit];
    [command waitUntilCompleted];
    if (command.status != MTLCommandBufferStatusCompleted) {
      NSLog(@"command failed: %@", command.error);
      return 1;
    }
    memcpy(outputs, result.contents, n * sizeof(uint32_t));
    return 0;
  }
}

int main(int argc, char **argv) {
  @autoreleasepool {
    id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
    if (!dev)
      return 2;
    printf("Metal device=%s\n", dev.name.UTF8String);
    NSError *err = nil;
    NSString *path = argc > 1 ? [NSString stringWithUTF8String:argv[1]] : @"kernels/metal/asif_math_core_cr.metal";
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
    id<MTLLibrary> lib = [dev newLibraryWithSource:[src stringByAppendingString:program] options:opts error:&err];
    id<MTLFunction> fn = [lib newFunctionWithName:@"probe_scale"];
    if (fn)
      pipeline = [dev newComputePipelineStateWithFunction:fn error:&err];
    if (!pipeline) {
      NSLog(@"%@", err);
      return 2;
    }
    queue = [dev newCommandQueue];
    source = [dev newBufferWithLength:sizeof operands options:MTLResourceStorageModeShared];
    result = [dev newBufferWithLength:sizeof outputs options:MTLResourceStorageModeShared];
    if (!queue || !source || !result)
      return 2;
    return compare_pairs(run);
  }
}
