/* 16-wide AVX-512F Strictly-Unfused MSE Squared-Error (`as_if_mse_sq16_avx512`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_mse_sq16_avx512(float *out, const float *pred, const float *target);
 *
 *   rdi = out, rsi = pred, rdx = target
 *   out[i] = (pred[i] - target[i]) * (pred[i] - target[i])
 *
 * Strictly unfused (`vsubps` + `vmulps`) so zero-residual invariance (`pred == target => +0.0f`)
 * and exact swap symmetry (`(p - t)^2 == (t - p)^2`) hold bit-for-bit!
 */
    .text
    .globl as_if_mse_sq16_avx512
    .type as_if_mse_sq16_avx512, @function
    .p2align 4
as_if_mse_sq16_avx512:
    vmovups (%rsi), %zmm0
    vmovups (%rdx), %zmm1
    vsubps  %zmm1, %zmm0, %zmm0
    vmulps  %zmm0, %zmm0, %zmm0
    vmovups %zmm0, (%rdi)
    vzeroupper
    ret
    .globl as_if_mse_sq16_avx512_end
as_if_mse_sq16_avx512_end:
    .size as_if_mse_sq16_avx512, .-as_if_mse_sq16_avx512
    .section .note.GNU-stack,"",@progbits
