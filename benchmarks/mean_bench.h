#ifndef AS_IF_MEAN_BENCH_H
#define AS_IF_MEAN_BENCH_H

#include <ggml.h>
#include <stdint.h>

// Private operator ABI at llama.cpp 1579b02, ggml/src/ggml-cpu/
// ggml-cpu-impl.h and ops.h. The driver checks the library hashes.
// One thread, contiguous F32 rank-two Tensors, no workspace required.
struct ggml_compute_params {
    int ith, nth;
    size_t wsize;
    void *wdata;
    struct ggml_threadpool *threadpool;
    bool use_ref;
};
typedef void (*MeanOp)(const struct ggml_compute_params *, struct ggml_tensor *);

#endif
