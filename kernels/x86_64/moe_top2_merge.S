/* 16-wide AVX-512F Strictly-Unfused Top-2 Mixture-of-Experts Weighted Dispatch Merge
 * (`as_if_moe_top2_merge16_avx512`, 17th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_moe_top2_merge16_avx512(float *dst, const float *e0, const float *e1,
 *                                      float w0, float w1);
 *
 *   rdi = dst, rsi = e0 (expert-0 output), rdx = e1 (expert-1 output),
 *   xmm0 = w0 (router gate weight 0), xmm1 = w1 (router gate weight 1).
 *
 * Computes strictly unfused (NO FMA contraction):
 *   dst[k] = fadd32(fmul32(w0, e0[k]), fmul32(w1, e1[k]))
 */
    .text
    .globl as_if_moe_top2_merge16_avx512
    .type as_if_moe_top2_merge16_avx512, @function
    .p2align 4
as_if_moe_top2_merge16_avx512:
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
    .globl as_if_moe_top2_merge16_avx512_end
as_if_moe_top2_merge16_avx512_end:
    .size as_if_moe_top2_merge16_avx512, .-as_if_moe_top2_merge16_avx512
    .section .note.GNU-stack,"",@progbits
