/* 16-wide AVX-512F Strictly-Unfused BLAS Level-1 AXPBY
 * (`as_if_axpby16_avx512`, 31st Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_axpby16_avx512(float *dst, const float *x, const float *y,
 *                             float alpha, float beta);
 *
 *   rdi = dst, rsi = x, rdx = y, xmm0 = alpha, xmm1 = beta.
 *
 * Computes strictly unfused (NO FMA contraction):
 *   dst[k] = fadd32(fmul32(alpha, x[k]), fmul32(beta, y[k]))
 *
 * Preserves exact swap symmetry `(alpha,x) <-> (beta,y)` and exact cancellation
 * `a*x + a*(-x) = +0.0f` (whereas FMA `fma(a, x, rn(a*(-x)))` leaks `+2^-46 = 0x28800000`!).
 */
    .text
    .globl as_if_axpby16_avx512
    .type as_if_axpby16_avx512, @function
    .p2align 4
as_if_axpby16_avx512:
    vbroadcastss %xmm0, %zmm2
    vbroadcastss %xmm1, %zmm3
    vmovups      (%rsi), %zmm0
    vmovups      (%rdx), %zmm1
    vmulps       %zmm0, %zmm2, %zmm0
    vmulps       %zmm1, %zmm3, %zmm1
    vaddps       %zmm1, %zmm0, %zmm0
    vmovups      %zmm0, (%rdi)
    vzeroupper
    ret
    .globl as_if_axpby16_avx512_end
as_if_axpby16_avx512_end:
    .size as_if_axpby16_avx512, .-as_if_axpby16_avx512
    .section .note.GNU-stack,"",@progbits
