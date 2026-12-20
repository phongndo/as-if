/* 16-wide AVX-512F Strictly-Unfused SwiGLU Gated-MLP Residual Epilogue
 * (`as_if_swiglu_res16_avx512`, 16th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_swiglu_res16_avx512(float *res, const float *gate, const float *up);
 *
 *   rdi = res (in-place residual stream), rsi = gate (SiLU(W_gate x)), rdx = up (W_up x).
 *
 * Computes strictly unfused (NO FMA contraction):
 *   res'[k] = fadd32(res[k], fmul32(gate[k], up[k]))
 */
    .text
    .globl as_if_swiglu_res16_avx512
    .type as_if_swiglu_res16_avx512, @function
    .p2align 4
as_if_swiglu_res16_avx512:
    vmovups      (%rdi), %zmm0
    vmovups      (%rsi), %zmm1
    vmovups      (%rdx), %zmm2
    vmulps       %zmm2, %zmm1, %zmm1
    vaddps       %zmm1, %zmm0, %zmm0
    vmovups      %zmm0, (%rdi)
    vzeroupper
    ret
    .globl as_if_swiglu_res16_avx512_end
as_if_swiglu_res16_avx512_end:
    .size as_if_swiglu_res16_avx512, .-as_if_swiglu_res16_avx512
    .section .note.GNU-stack,"",@progbits
