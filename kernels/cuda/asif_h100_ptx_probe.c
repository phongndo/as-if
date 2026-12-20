/* Local NVPTX SM_90 Hopper Codegen Pre-Validator (compiled on z with LLVM 23!).
 * Verifies that every strict IEEE-754 primitive in kernels/cuda/asif_cuda_math.h
 * lowers to exact SM_90 PTX instructions (div.rn.f32, sqrt.rn.f32, add.rn.f32,
 * mul.rn.f32, fma.rn.f32) with ZERO approximate rcp.approx/rsqrt.approx leaks. */
#pragma STDC FP_CONTRACT OFF
#include "asif_cuda_math.h"

void ptx_bf16_kernel(const uint32_t *in, uint16_t *out, uint32_t i) {
    out[i] = asif_f32_to_bf16_rne(in[i]);
}

void ptx_hypot_lt_kernel(const float *x, const float *y, float r, int *out, uint32_t i) {
    out[i] = asif_hypot_lt_f32(x[i], y[i], r);
}

void ptx_cbrtf_cr_kernel(const float *x, float *out, uint32_t i) {
    out[i] = asif_cbrtf_cr(x[i]);
}

void ptx_rsqrtf_cr_kernel(const float *x, float *out, uint32_t i) {
    out[i] = asif_rsqrtf_cr(x[i]);
}

void ptx_exp2_sigmoid_rope_kernel(const float *x, float *out, uint32_t pos, uint32_t j, uint32_t i) {
    float c, s;
    asif_sincos_cw(asif_mul((float)pos, asif_rope_inv_freq(j, 0xbf04e08bu)), &c, &s);
    out[i] = asif_add(asif_mul(asif_sigmoid_poly(x[i]), c), asif_mul(asif_scale_pow2_down(x[i], 3), s));
}
