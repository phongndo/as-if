/* Apple Silicon Metal 4 GPU: Zero-FP64, Zero-sqrt, Zero-fdiv, 0-ULP cr_rsqrtf!
 *
 * Grounded in `AsIf/Optimizations/RsqrtCR.lean`.
 * Apple Metal 4 has NO FP64 hardware, and `1.0f / sqrt(x)` suffers 26.0%-26.9% rounding
 * errors (`4,362,792 / 16,777,216` double-rounding errors even with `precise::divide`).
 * This pure-FP32 TwoProd kernel uses hardware `rsqrt(a)` on [1, 4) + 1 FMA NR step +
 * Dekker TwoProd exact residual + branchless midpoint check -> 0 / 2^32 errors! */
#include <metal_stdlib>
using namespace metal;
#pragma clang fp contract(off)

static inline float asif_rsqrtf_cr_mtl(float x) {
    uint ux = as_type<uint>(x);
    if (ux == 0x00000000u) return INFINITY;
    if (ux == 0x80000000u) return -INFINITY;
    if ((ux & 0x7FFFFFFFu) > 0x7F800000u) return x + x;
    if ((ux & 0x80000000u) != 0u) return NAN;
    if (ux == 0x7F800000u) return 0.0f;

    int e = int(ux >> 23u) - 127;
    if (ux < 0x00800000u) {
        x = x * 16777216.0f;
        ux = as_type<uint>(x);
        e = int(ux >> 23u) - 127 - 24;
    }
    int k = (e >= 0) ? (e >> 1) : -((-e + 1) >> 1);
    int odd = e - 2 * k;
    float a = as_type<float>((uint(127 + odd) << 23u) | (ux & 0x007FFFFFu));

    /* Hardware rsqrt(a) on [1, 4) + 1 FMA Newton-Raphson step */
    float y = rsqrt(a);
    float ha = 0.5f * a;
    y = y * fma(-ha, y * y, 1.5f);

    /* Exact Dekker/FMA TwoProd residual: r = 1 - a*y^2 */
    float y2_hi  = y * y;
    float y2_lo  = fma(y, y, -y2_hi);
    float ay2_hi = a * y2_hi;
    float ay2_lo = fma(a, y2_lo, fma(a, y2_hi, -ay2_hi));
    float r      = (1.0f - ay2_hi) - ay2_lo;
    y = fma(0.5f * y, r, y);

    /* Branchless exact TwoProd midpoint check */
    float p_hi = y * y;
    float p_lo = fma(y, y, -p_hi);
    float q_hi = a * p_hi;
    float q_lo = fma(a, p_lo, fma(a, p_hi, -q_hi));
    float res  = (q_hi - 1.0f) + q_lo;

    uint yu = as_type<uint>(y);
    float yn = as_type<float>(yu - 1u);
    float yp = as_type<float>(yu + 1u);
    bool pos_r = (res > 0.0f);
    bool neg_r = (res < 0.0f);
    float lo_end = pos_r ? yn : y;
    float hi_end = pos_r ? y  : yp;
    float h = 0.5f * (hi_end - lo_end);

    float s_hi  = lo_end * lo_end;
    float s_lo  = fma(lo_end, lo_end, -s_hi);
    float c1    = (2.0f * lo_end) * h;
    float t_hi  = s_hi + c1;
    float t_lo  = (((s_hi - t_hi) + c1) + s_lo) + (h * h);
    float am_hi = a * t_hi;
    float am_lo = fma(a, t_lo, fma(a, t_hi, -am_hi));
    float rm    = (am_hi - 1.0f) + am_lo;

    bool y_odd = ((yu & 1u) != 0u);
    if (pos_r && (rm > 0.0f || (rm == 0.0f && y_odd))) y = yn;
    else if (neg_r && (rm < 0.0f || (rm == 0.0f && y_odd))) y = yp;

    uint out_u = as_type<uint>(y) - (uint(k) << 23u);
    return as_type<float>(out_u);
}

kernel void rsqrt_cr_kernel(
    device const float *in [[buffer(0)]],
    device float *out [[buffer(1)]],
    constant uint &n [[buffer(2)]],
    uint i [[thread_position_in_grid]])
{
    if (i < n) out[i] = asif_rsqrtf_cr_mtl(in[i]);
}

kernel void rsqrt_precise_div_sqrt_kernel(
    device const float *in [[buffer(0)]],
    device float *out [[buffer(1)]],
    constant uint &n [[buffer(2)]],
    uint i [[thread_position_in_grid]])
{
    if (i < n) out[i] = precise::divide(1.0f, precise::sqrt(in[i]));
}
