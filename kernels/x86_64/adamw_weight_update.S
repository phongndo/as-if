/* 16-wide AVX-512F Strictly-Unfused Deterministic AdamW Pass-2 Decoupled Weight-Decay +
 * Parameter Update (`as_if_adamw_weight_update16_avx512`, 15th Complete 3-ISA Raw-ELF
 * Equivalence Pillar — Completing ALL of AdamW in Raw Decoded 3-ISA Machine Code!).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_adamw_weight_update16_avx512(float *w, const float *step,
 *                                           float wd_scale, float lr_hat);
 *
 *   rdi = w (in-place weights), rsi = step (normalized Adam step m_hat/(sqrt(v_hat)+eps)),
 *   xmm0 = wd_scale (1 - lr * weight_decay), xmm1 = lr_hat (bias-corrected lr).
 *
 * Computes strictly unfused (NO FMA contraction):
 *   w'[k] = fsub32(fmul32(wd_scale, w[k]), fmul32(lr_hat, step[k]))
 */
    .text
    .globl as_if_adamw_weight_update16_avx512
    .type as_if_adamw_weight_update16_avx512, @function
    .p2align 4
as_if_adamw_weight_update16_avx512:
    vbroadcastss %xmm0, %zmm2
    vbroadcastss %xmm1, %zmm3
    vmovups      (%rdi), %zmm0
    vmovups      (%rsi), %zmm1
    vmulps       %zmm0, %zmm2, %zmm0
    vmulps       %zmm1, %zmm3, %zmm1
    vsubps       %zmm1, %zmm0, %zmm0
    vmovups      %zmm0, (%rdi)
    vzeroupper
    ret
    .globl as_if_adamw_weight_update16_avx512_end
as_if_adamw_weight_update16_avx512_end:
    .size as_if_adamw_weight_update16_avx512, .-as_if_adamw_weight_update16_avx512
    .section .note.GNU-stack,"",@progbits
