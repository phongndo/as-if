/* 16-wide AVX-512F Strictly-Unfused Two-Output SwiGLU Bilinear Backward
 * (`as_if_swiglu_bwd16_avx512`, 30th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_swiglu_bwd16_avx512(
 *       float *dgate, float *dup,
 *       const float *dy, const float *gate, const float *up);
 *
 *   rdi = dgate, rsi = dup, rdx = dy, rcx = gate, r8 = up.
 *
 * Computes strictly unfused per-lane bilinear gate-up Jacobian gradients:
 *   dgate[k] = fmul32(dy[k], up[k])
 *   dup[k]   = fmul32(dy[k], gate[k])
 */
    .text
    .globl as_if_swiglu_bwd16_avx512
    .type as_if_swiglu_bwd16_avx512, @function
    .p2align 4
as_if_swiglu_bwd16_avx512:
    vmovups    (%rdx), %zmm0
    vmovups    (%rcx), %zmm1
    vmovups    (%r8),  %zmm2
    vmulps     %zmm2, %zmm0, %zmm2
    vmulps     %zmm1, %zmm0, %zmm1
    vmovups    %zmm2, (%rdi)
    vmovups    %zmm1, (%rsi)
    vzeroupper
    ret
    .globl as_if_swiglu_bwd16_avx512_end
as_if_swiglu_bwd16_avx512_end:
    .size as_if_swiglu_bwd16_avx512, .-as_if_swiglu_bwd16_avx512
    .section .note.GNU-stack,"",@progbits
