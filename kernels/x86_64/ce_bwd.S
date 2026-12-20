/* 16-wide AVX-512F Strictly-Unfused Softmax-Cross-Entropy Backward Gradient (`as_if_ce_bwd16_avx512`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_ce_bwd16_avx512(float *dx, const float *p, const float *y, float scale);
 *
 *   rdi = dx, rsi = p, rdx = y, xmm0 = scale
 *   dx[i] = (p[i] - y[i]) * scale
 *
 * Strictly unfused (`vsubps` + `vmulps`) so zero-loss gradient invariance (`p[i] = y[i] => dx[i] = +0.0f`)
 * is preserved bit-for-bit (whereas distributive FMA `fmaf(p, scale, -(y * scale))` leaks `+2^-46 = 0x28800000`!).
 */
    .text
    .globl as_if_ce_bwd16_avx512
    .type as_if_ce_bwd16_avx512, @function
    .p2align 4
as_if_ce_bwd16_avx512:
    vbroadcastss %xmm0, %zmm2
    vmovups      (%rsi), %zmm0
    vmovups      (%rdx), %zmm1
    vsubps       %zmm1, %zmm0, %zmm0
    vmulps       %zmm2, %zmm0, %zmm0
    vmovups      %zmm0, (%rdi)
    vzeroupper
    ret
    .globl as_if_ce_bwd16_avx512_end
as_if_ce_bwd16_avx512_end:
    .size as_if_ce_bwd16_avx512, .-as_if_ce_bwd16_avx512
    .section .note.GNU-stack,"",@progbits
