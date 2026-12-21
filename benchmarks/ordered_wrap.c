// Identical ABI adapter for each compiler and pipeline.
#include "mean_bench.h"
#include <string.h>
extern void LOOP(const float *, float *, unsigned, unsigned, float) __attribute__((visibility("hidden")));

__attribute__((noinline, aligned(64))) void ARM(const struct ggml_compute_params *p,
                                                struct ggml_tensor *dst) {
    (void)p;
    float eps;
    memcpy(&eps, dst->op_params, sizeof eps);
    LOOP(dst->src[0]->data, dst->data, dst->ne[0], dst->ne[1], eps);
}
