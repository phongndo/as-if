/* 16-wide AVX-512F Strictly-Unfused FlashAttention / Softmax Score-Scale + Shift-Max
 * (`as_if_attn_score_shift16_avx512`, 14th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_attn_score_shift16_avx512(float *dst, const float *qk,
 *                                        float inv_sqrt_d, float row_max);
 *
 *   rdi = dst, rsi = qk, xmm0 = inv_sqrt_d (1/sqrt(d_k)), xmm1 = row_max.
 *
 * Computes strictly unfused (NO FMA contraction):
 *   dst[k] = fsub32(fmul32(inv_sqrt_d, qk[k]), row_max)
 *
 * Why strictly unfused? At inv_sqrt_d = qk = 1 + 2^-22 (0x3f800002),
 * row_max = fmul32(inv_sqrt_d, qk) = 1 + 2^-21 (0x3f800004):
 *   - Strictly unfused: dst[k] = 0.0f (0x00000000) -> preserves FlashAttention invariant s' <= 0!
 *   - Compiler FMA contraction: fma(inv_sqrt_d, qk, -row_max) = +2^-44 (0x29800000) > 0!
 */
    .text
    .globl as_if_attn_score_shift16_avx512
    .type as_if_attn_score_shift16_avx512, @function
    .p2align 4
as_if_attn_score_shift16_avx512:
    vbroadcastss %xmm0, %zmm2
    vbroadcastss %xmm1, %zmm3
    vmovups      (%rsi), %zmm0
    vmulps       %zmm0, %zmm2, %zmm0
    vsubps       %zmm3, %zmm0, %zmm0
    vmovups      %zmm0, (%rdi)
    vzeroupper
    ret
    .globl as_if_attn_score_shift16_avx512_end
as_if_attn_score_shift16_avx512_end:
    .size as_if_attn_score_shift16_avx512, .-as_if_attn_score_shift16_avx512
    .section .note.GNU-stack,"",@progbits
