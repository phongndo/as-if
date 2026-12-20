/* 16-wide AVX-512F Strictly-Unfused LayerNorm Backward Gradient (`as_if_layernorm_bwd16_avx512`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_layernorm_bwd16_avx512(float *dx, const float *g, const float *xhat,
 *                                     float c1, float c2, float inv_std);
 *
 *   rdi = dx, rsi = g, rdx = xhat, xmm0 = c1, xmm1 = c2, xmm2 = inv_std
 *   dx[i] = ((g[i] - c1) - (xhat[i] * c2)) * inv_std
 *
 * Strictly unfused (`vsubps` + `vmulps` + `vsubps` + `vmulps`) so zero-mean & radial
 * orthogonality `g - c1 - xhat*c2 = +0.0f` is preserved bit-for-bit (whereas FMA
 * contraction `fmaf(-xhat, c2, g - c1)` leaks nonzero gradient `-2^-46 = 0xa8800000`!).
 */
    .text
    .globl as_if_layernorm_bwd16_avx512
    .type as_if_layernorm_bwd16_avx512, @function
    .p2align 4
as_if_layernorm_bwd16_avx512:
    vbroadcastss %xmm0, %zmm3
    vbroadcastss %xmm1, %zmm4
    vbroadcastss %xmm2, %zmm5
    vmovups      (%rsi), %zmm0
    vmovups      (%rdx), %zmm1
    vsubps       %zmm3, %zmm0, %zmm0
    vmulps       %zmm4, %zmm1, %zmm1
    vsubps       %zmm1, %zmm0, %zmm0
    vmulps       %zmm5, %zmm0, %zmm0
    vmovups      %zmm0, (%rdi)
    vzeroupper
    ret
    .globl as_if_layernorm_bwd16_avx512_end
as_if_layernorm_bwd16_avx512_end:
    .size as_if_layernorm_bwd16_avx512, .-as_if_layernorm_bwd16_avx512
    .section .note.GNU-stack,"",@progbits
