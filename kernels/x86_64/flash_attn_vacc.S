/* 16-wide AVX-512F Strictly-Unfused Deterministic FlashAttention-2 Online Value-Accumulate
 * (`as_if_flash_attn_vacc16_avx512`, 19th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_flash_attn_vacc16_avx512(float *acc, const float *v,
 *                                       float alpha, float prob);
 *
 *   rdi = acc (in-place output accumulator), rsi = v (value vector),
 *   xmm0 = alpha (online softmax rescale exp(m_old - m_new)),
 *   xmm1 = prob  (attention weight exp(score - m_new)).
 *
 * Computes strictly unfused (NO FMA contraction):
 *   acc[k] = fadd32(fmul32(alpha, acc[k]), fmul32(prob, v[k]))
 */
    .text
    .globl as_if_flash_attn_vacc16_avx512
    .type as_if_flash_attn_vacc16_avx512, @function
    .p2align 4
as_if_flash_attn_vacc16_avx512:
    vbroadcastss %xmm0, %zmm2
    vbroadcastss %xmm1, %zmm3
    vmovups      (%rdi), %zmm0
    vmovups      (%rsi), %zmm1
    vmulps       %zmm0, %zmm2, %zmm0
    vmulps       %zmm1, %zmm3, %zmm1
    vaddps       %zmm1, %zmm0, %zmm0
    vmovups      %zmm0, (%rdi)
    vzeroupper
    ret
    .globl as_if_flash_attn_vacc16_avx512_end
as_if_flash_attn_vacc16_avx512_end:
    .size as_if_flash_attn_vacc16_avx512, .-as_if_flash_attn_vacc16_avx512
    .section .note.GNU-stack,"",@progbits
