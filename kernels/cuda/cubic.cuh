#ifndef ASIF_CUBIC_CUH
#define ASIF_CUBIC_CUH

#include <cuda_runtime.h>

// Binary32 nearest-even with gradual underflow except at the explicit
// normal-grid estimates. Only result bits are observed. The .ftz estimates
// are never applied to subnormal inputs or near subnormal results.
// See docs/staged-root.md for the integer midpoint checks.
namespace asif_cubic {

__device__ __forceinline__ float finish(float y, float r) {
    float d = __fmaf_ru(-y, r, 1.0f);
    float t = __fmaf_ru(d, d, d);
    return __fmaf_rn(r, t, r);
}

__device__ __forceinline__ float inverse(float v) {
    const unsigned word = __float_as_uint(v);
    const unsigned mag = word & 0x7fffffff;
    if (mag - 0x00800000u >= 0x7e000000u - 0x00800000u)
        return __fdiv_rn(1.0f, v);
    float y = __uint_as_float(mag), r;
    asm("rcp.approx.ftz.f32 %0, %1;" : "=f"(r) : "f"(y));
    return __uint_as_float((word & 0x80000000u) | __float_as_uint(finish(y, r)));
}

__device__ __forceinline__ bool common(unsigned w) {
    return w - 0x0c800000u < 0x7f800000u - 0x0c800000u;
}

__device__ __forceinline__ bool danger(unsigned w) {
    // Offsets of normalized words 3fa97bef, 3ffc114a and 406e9372.
    const unsigned k = (w - 0x3f800000u) & 0xffffffu;
    return k == 0x297bef || k == 0x7c114a || k == 0xee9372;
}

__device__ __forceinline__ float estimate(float x) {
    float r;
    asm("rsqrt.approx.ftz.f32 %0, %1;" : "=f"(r) : "f"(x));
    return r;
}

__device__ __forceinline__ float short_root(float x, float r) {
    const float s = __fmul_rn(x, r);
    return __fmaf_rn(__fmul_rn(0.5f, r), __fmaf_rn(-s, s, x), s);
}

template <bool guard> __device__ __forceinline__ float staged(float x) {
    unsigned w = __float_as_uint(x);
    if (!common(w) || (guard && danger(w)))
        return __fdiv_rn(1.0f, __fsqrt_rn(x));
    float r = estimate(x);
    return finish(short_root(x, r), r);
}

// For |r sqrt(x) - 1| <= 2.15u. The rounded root is not observable.
// All three permitted seeds at the only visible exception end with
// staged results ...07, ...07, ...08. Preserve odd, decrement even.
__device__ __forceinline__ float staged_only(float x) {
    const unsigned w = __float_as_uint(x);
    if (!common(w))
        return __fdiv_rn(1.0f, __fsqrt_rn(x));
    const float r = estimate(x);
    unsigned z = __float_as_uint(finish(short_root(x, r), r));
    if ((w & 0xffffffu) == 0xfc114au)
        z = (z - 1) | 1u;
    return __uint_as_float(z);
}

} // namespace asif_cubic
#endif
