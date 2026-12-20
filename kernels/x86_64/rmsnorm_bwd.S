/* 16-wide AVX-512F Strictly-Unfused RMSNorm Backward Gradient (`as_if_rmsnorm_bwd16_avx512`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_rmsnorm_bwd16_avx512(float *dx, const float *dy, const float *g,
 *                                   const float *x, float c, float inv_rms);
 *
 *   rdi = dx, rsi = dy, rdx = g, rcx = x, xmm0 = c, xmm1 = inv_rms
 *   dx[i] = ((dy[i] * g[i]) - (x[i] * c)) * inv_rms
 *
 * Strictly unfused (`vmulps` + `vmulps` + `vsubps` + `vmulps`) so radial scale-invariance
 * orthogonality `dy*g - x*c = +0.0f` is preserved bit-for-bit (whereas FMA contraction
 * leaks nonzero radial gradient `0x29400000`!).
 */
    .text
    .globl as_if_rmsnorm_bwd16_avx512
    .type as_if_rmsnorm_bwd16_avx512, @function
    .p2align 4
as_if_rmsnorm_bwd16_avx512:
    vbroadcastss %xmm0, %zmm4
    vbroadcastss %xmm1, %zmm5
    vmovups      (%rsi), %zmm0
    vmovups      (%rdx), %zmm1
    vmovups      (%rcx), %zmm2
    vmulps       %zmm1, %zmm0, %zmm0
    vmulps       %zmm4, %zmm2, %zmm2
    vsubps       %zmm2, %zmm0, %zmm0
    vmulps       %zmm5, %zmm0, %zmm0
    vmovups      %zmm0, (%rdi)
    vzeroupper
    ret
    .globl as_if_rmsnorm_bwd16_avx512_end
as_if_rmsnorm_bwd16_avx512_end:
    .size as_if_rmsnorm_bwd16_avx512, .-as_if_rmsnorm_bwd16_avx512
    .section .note.GNU-stack,"",@progbits
