/* 16-wide AVX-512F Strictly-Unfused Deterministic AdamW First & Second Moment EMA Update
 * (`as_if_adamw_moments16_avx512`, 13th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_adamw_moments16_avx512(float *m, float *v, const float *g,
 *                                     float b1, float om1, float b2, float om2);
 *
 *   rdi = m (in-place 1st moment), rsi = v (in-place 2nd moment), rdx = g (gradient),
 *   xmm0 = b1 (beta1), xmm1 = om1 (1 - beta1), xmm2 = b2 (beta2), xmm3 = om2 (1 - beta2).
 *
 * Computes strictly unfused (NO FMA contraction):
 *   m'[k] = fadd32(fmul32(b1, m[k]), fmul32(om1, g[k]))
 *   v'[k] = fadd32(fmul32(b2, v[k]), fmul32(om2, fmul32(g[k], g[k])))
 */
    .text
    .globl as_if_adamw_moments16_avx512
    .type as_if_adamw_moments16_avx512, @function
    .p2align 4
as_if_adamw_moments16_avx512:
    vbroadcastss %xmm0, %zmm4
    vbroadcastss %xmm1, %zmm5
    vbroadcastss %xmm2, %zmm6
    vbroadcastss %xmm3, %zmm7
    vmovups      (%rdi), %zmm0
    vmovups      (%rsi), %zmm1
    vmovups      (%rdx), %zmm2
    vmulps       %zmm0, %zmm4, %zmm0
    vmulps       %zmm2, %zmm5, %zmm3
    vaddps       %zmm3, %zmm0, %zmm0
    vmulps       %zmm2, %zmm2, %zmm2
    vmulps       %zmm1, %zmm6, %zmm1
    vmulps       %zmm2, %zmm7, %zmm2
    vaddps       %zmm2, %zmm1, %zmm1
    vmovups      %zmm0, (%rdi)
    vmovups      %zmm1, (%rsi)
    vzeroupper
    ret
    .globl as_if_adamw_moments16_avx512_end
as_if_adamw_moments16_avx512_end:
    .size as_if_adamw_moments16_avx512, .-as_if_adamw_moments16_avx512
    .section .note.GNU-stack,"",@progbits
