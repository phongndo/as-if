#include "mean_bench.h"
#include "observed_scale.h"

__attribute__((noinline, aligned(64))) void observed(const struct ggml_compute_params *p,
                                                     struct ggml_tensor *dst) {
    (void)p;
    float eps;
    memcpy(&eps, dst->op_params, sizeof eps);
    as_if_rms_observed(dst->src[0]->data, dst->data, dst->ne[0], dst->ne[1], eps);
}

// Diagnostic run, outside the timing window.
size_t scale_accepts(const float *x, uint32_t n, uint32_t rows) {
    size_t hits = 0;
    double r = 1.0 / (double)n;
    for (; rows; --rows, x += n) {
        float out;
        hits += n >= 32 && as_if_try_scale(as_if_mean_tree(x, n), n, r, 1e-6f, &out);
    }
    return hits;
}
