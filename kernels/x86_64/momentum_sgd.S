/* 16-wide AVX-512F Strictly-Unfused Heavy-Ball Momentum SGD Step
 * (`as_if_momentum_sgd16_avx512`, 29th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_momentum_sgd16_avx512(
 *       float *w_out, float *v_out,
 *       const float *w_in, const float *v_in, const float *g,
 *       float mu, float lr);
 *
 *   rdi = w_out, rsi = v_out, rdx = w_in, rcx = v_in, r8 = g,
 *   xmm0 = mu, xmm1 = lr.
 *
 * Computes strictly unfused (NO FMA contraction):
 *   v_out[k] = fadd32(fmul32(mu, v_in[k]), g[k])
 *   w_out[k] = fsub32(w_in[k], fmul32(lr, v_out[k]))
 */
    .text
    .globl as_if_momentum_sgd16_avx512
    .type as_if_momentum_sgd16_avx512, @function
    .p2align 4
as_if_momentum_sgd16_avx512:
    vbroadcastss %xmm0, %zmm3
    vbroadcastss %xmm1, %zmm4
    vmovups      (%rdx), %zmm0
    vmovups      (%rcx), %zmm1
    vmovups      (%r8),  %zmm2
    vmulps       %zmm1, %zmm3, %zmm1
    vaddps       %zmm2, %zmm1, %zmm1
    vmovups      %zmm1, (%rsi)
    vmulps       %zmm1, %zmm4, %zmm2
    vsubps       %zmm2, %zmm0, %zmm0
    vmovups      %zmm0, (%rdi)
    vzeroupper
    ret
    .globl as_if_momentum_sgd16_avx512_end
as_if_momentum_sgd16_avx512_end:
    .size as_if_momentum_sgd16_avx512, .-as_if_momentum_sgd16_avx512
    .section .note.GNU-stack,"",@progbits
