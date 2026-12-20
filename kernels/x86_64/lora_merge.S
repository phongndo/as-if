/* 16-wide AVX-512F Strictly-Unfused Deterministic LoRA Low-Rank Adapter Residual Merge
 * (`as_if_lora_merge16_avx512`, 18th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_lora_merge16_avx512(float *dst, const float *base, const float *delta,
 *                                  float alpha);
 *
 *   rdi = dst, rsi = base (frozen backbone projection), rdx = delta (B·A·x adapter output),
 *   xmm0 = alpha (LoRA scale = lora_alpha / rank).
 *
 * Computes strictly unfused (NO FMA contraction):
 *   dst[k] = fadd32(base[k], fmul32(alpha, delta[k]))
 */
    .text
    .globl as_if_lora_merge16_avx512
    .type as_if_lora_merge16_avx512, @function
    .p2align 4
as_if_lora_merge16_avx512:
    vbroadcastss %xmm0, %zmm2
    vmovups      (%rsi), %zmm0
    vmovups      (%rdx), %zmm1
    vmulps       %zmm1, %zmm2, %zmm1
    vaddps       %zmm1, %zmm0, %zmm0
    vmovups      %zmm0, (%rdi)
    vzeroupper
    ret
    .globl as_if_lora_merge16_avx512_end
as_if_lora_merge16_avx512_end:
    .size as_if_lora_merge16_avx512, .-as_if_lora_merge16_avx512
    .section .note.GNU-stack,"",@progbits
