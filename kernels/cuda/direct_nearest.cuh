#ifndef ASIF_CUDA_DIRECT_NEAREST_CUH
#define ASIF_CUDA_DIRECT_NEAREST_CUH
#include "direct_root.cuh"

namespace asif_direct {
// Supplied estimate g within 2.5 * 2^-24 relative error. Keep v on
// the shorter path through t. The assignment of g to the multiply
// instead of the final FMA matters. See HalleyIEEE.positive.
template <bool tuned = true> __device__ __forceinline__ float parallel(float x, float g) {
    float s = __fmul_rn(x, g);
    float t = __fmaf_rn(-s, g, 1.0f);
    float e = __fmaf_rn(x, g, -s);
    float r = __fmaf_rn(-e, g, t);
    float v = __fmaf_rn(tuned ? 0.4375f : 0.375f, t, 0.5f);
    return __fmaf_rn(__fmul_rn(g, r), v, g);
}

// Requires a tighter estimate or independent qualification on the
// device. The PTX bound alone is insufficient. See LinearIEEE.correct_iff.
__device__ __forceinline__ float linear(float x, float g) {
    float s = __fmul_rn(x, g);
    float t = __fmaf_rn(-s, g, 1.0f);
    float e = __fmaf_rn(x, g, -s);
    float r = __fmaf_rn(-e, g, t);
    float u = __fmaf_rn(0.5f, r, 0x1.4p-48f);
    return __fmaf_rn(g, u, g);
}
} // namespace asif_direct
#endif
