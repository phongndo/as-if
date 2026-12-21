#ifndef ASIF_CUDA_DIRECT_ROOT_CUH
#define ASIF_CUDA_DIRECT_ROOT_CUH

#include <cuda_runtime.h>

// One rounding of 1/sqrt(x). Positive finite binary32, gradual underflow,
// output bits only. The .ftz estimate is valid here for normal inputs only.
// See AsIf.LateIEEE.positive for the seed condition and exact word graph.
namespace asif_direct {
template <bool normal> __device__ __forceinline__ float estimate(float x) {
    float g;
    if constexpr (normal)
        asm("rsqrt.approx.ftz.f32 %0, %1;" : "=f"(g) : "f"(x));
    else
        asm("rsqrt.approx.f32 %0, %1;" : "=f"(g) : "f"(x));
    return g;
}

template <bool upward = true> __device__ __forceinline__ float finish(float x, float g) {
    float s = __fmul_rn(x, g);
    float e = __fmaf_rn(x, g, -s);
    float t = __fmaf_rn(-s, g, 1.0f);
    float r = __fmaf_rn(-e, g, t);
    float v = __fmaf_rn(0x1.2p-2f, t, 0.5f);
    float u = upward ? __fmul_ru(r, v) : __fmul_rn(r, v);
    return __fmaf_rn(g, u, g);
}

template <bool normal = false> __device__ __forceinline__ float root(float x) {
    return finish(x, estimate<normal>(x));
}
} // namespace asif_direct
#endif
