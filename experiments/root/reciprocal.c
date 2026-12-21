/* Unannotated vectorization and unrolling. Each output site is independent.
 * See benchmarks/staged-plan.md for the FP contract and layouts. */
#include <math.h>
#include <stddef.h>

void root_map(const float *restrict x, float *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = 1.0f / sqrtf(x[i]);
}

void root_normalize(const float *restrict in, float *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++) {
        float x = in[i], y = in[i + n], z = in[i + 2 * n];
        float r = 1.0f / sqrtf((x * x + y * y) + z * z);
        out[i] = x * r;
        out[i + n] = y * r;
        out[i + 2 * n] = z * r;
    }
}

/* One softened pair contribution per site. Inputs are displacements
 * and positive masses. This stage excludes the subsequent reduction. */
void root_force(const float *restrict in, float *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++) {
        float x = in[i], y = in[i + n], z = in[i + 2 * n], mass = in[i + 3 * n];
        float d = ((x * x + y * y) + z * z) + 0x1p-16f;
        float inv = 1.0f / sqrtf(d);
        float scale = ((mass * inv) * inv) * inv;
        out[i] = x * scale;
        out[i + n] = y * scale;
        out[i + 2 * n] = z * scale;
    }
}

/* Dependence control. The normal loop should stay scalar. */
void root_chain(const float *restrict x, float *restrict out, size_t n) {
    float z = 1.0f;
    for (size_t i = 0; i < n; i++)
        z = 1.0f / sqrtf(x[i] + z);
    out[0] = z;
}
