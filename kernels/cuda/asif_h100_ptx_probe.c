/* Cross-lower the C branch of selected helpers to sm_90 PTX.
 * This does not test the __CUDA_ARCH__ definitions or execution. */
#pragma STDC FP_CONTRACT OFF
#include "asif_cuda_math.h"
#include "root_check.h"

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

int ptx_check_cbrt(uint32_t x, uint32_t y) {
    return asif_accept_cbrt(x, y);
}

int ptx_check_rsqrt(uint32_t x, uint32_t y) {
    return asif_accept_rsqrt(x, y);
}
