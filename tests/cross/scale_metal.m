// Append a caller to each complete source. Only the input and index go
// to the GPU. The reference is scalbnf on the host after synchronization.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include "scale_vectors.h"

static int probe(id<MTLDevice> dev, NSString *path) {
    NSError *error = nil;
    NSString *src = [NSString stringWithContentsOfFile:path
        encoding:NSUTF8StringEncoding error:&error];
    if (!src) {
        NSLog(@"%@", error);
        return 2;
    }
    NSString *caller = [NSString stringWithFormat:
        @"\nkernel void scale_probe(device const uint *input [[buffer(0)]],"
         "device uint *output [[buffer(1)]],uint i [[thread_position_in_grid]]) {"
         "float x = as_type<float>(input[i]);"
         "output[i] = as_type<uint>(asif_scale_pow2_down(x,int(i %% %uu)));}\n",
         (unsigned)scale_shifts];
    MTLCompileOptions *opts = [MTLCompileOptions new];
    opts.mathMode = MTLMathModeSafe;
    opts.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
    id<MTLLibrary> lib = [dev newLibraryWithSource:[src stringByAppendingString:caller]
        options:opts error:&error];
    if (!lib) {
        NSLog(@"%@", error);
        return 2;
    }
    id<MTLFunction> fn = [lib newFunctionWithName:@"scale_probe"];
    id<MTLComputePipelineState> pipe = [dev newComputePipelineStateWithFunction:fn error:&error];
    if (!pipe) {
        NSLog(@"%@", error);
        return 2;
    }
    id<MTLCommandQueue> queue = [dev newCommandQueue];
    id<MTLCommandBuffer> cmd = [queue commandBuffer];
    id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
    const size_t bytes = vector_count * sizeof(uint32_t);
    id<MTLBuffer> input = [dev newBufferWithLength:bytes options:MTLResourceStorageModeShared];
    id<MTLBuffer> output = [dev newBufferWithLength:bytes options:MTLResourceStorageModeShared];
    if (!enc || !input || !output) return 2;
    uint32_t *x = input.contents, *y = output.contents;
    for (unsigned i = 0; i < vector_count; ++i) x[i] = vector_word(i);
    memset(y, 0xcd, bytes);
    [enc setComputePipelineState:pipe];
    [enc setBuffer:input offset:0 atIndex:0];
    [enc setBuffer:output offset:0 atIndex:1];
    [enc dispatchThreads:MTLSizeMake(vector_count, 1, 1)
        threadsPerThreadgroup:MTLSizeMake(pipe.threadExecutionWidth, 1, 1)];
    [enc endEncoding];
    [cmd commit];
    [cmd waitUntilCompleted];
    if (cmd.status != MTLCommandBufferStatusCompleted) {
        NSLog(@"%@", cmd.error);
        return 2;
    }
    unsigned wrong = 0;
    for (unsigned i = 0; i < vector_count; ++i) {
        uint32_t w = vector_word(i), want = expected_word(i, w);
        if ((x[i] != w || y[i] != want) && wrong++ < 4)
            printf("x=%08x s=%u want=%08x got=%08x\n", w, i % scale_shifts, want, y[i]);
    }
    printf("%s checked=%u wrong=%u\n", path.UTF8String, vector_count, wrong);
    return wrong != 0;
}

int main(void) {
    @autoreleasepool {
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev || scaled_word(1, 1) != 2 || scaled_word(5, -1) != 2) return 2;
        printf("%s\n", dev.name.UTF8String);
        int a = probe(dev, @"kernels/metal/asif_llm.metal");
        int b = probe(dev, @"kernels/metal/asif_transformer.metal");
        return a > b ? a : b;
    }
}
