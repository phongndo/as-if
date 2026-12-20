/* Knuth TwoSum with v = RN(s - a) after s = RN(a + b).
 *   void as_if_eft_twosum16_avx512(float *s_out, float *e_out, const float *a, const float *b);
 *
 * For finite binary32 operands, gradual underflow and nearest-even,
 * the error is exact if s and v are both finite. For the exceptional
 * inputs with finite s and infinite v, the error is a quiet NaN.
 * See docs/addition-errors.md and AsIf/Optimizations/TwoSumExecution.lean.
 */
    .text
    .globl as_if_eft_twosum16_avx512
    .type as_if_eft_twosum16_avx512, @function
    .p2align 4
as_if_eft_twosum16_avx512:
    vmovups (%rdx), %zmm0
    vmovups (%rcx), %zmm1
    vaddps  %zmm1, %zmm0, %zmm2
    vsubps  %zmm0, %zmm2, %zmm3
    vsubps  %zmm3, %zmm2, %zmm4
    vsubps  %zmm4, %zmm0, %zmm0
    vsubps  %zmm3, %zmm1, %zmm1
    vaddps  %zmm1, %zmm0, %zmm0
    vmovups %zmm2, (%rdi)
    vmovups %zmm0, (%rsi)
    vzeroupper
    ret
    .globl as_if_eft_twosum16_avx512_end
as_if_eft_twosum16_avx512_end:
    .size as_if_eft_twosum16_avx512, .-as_if_eft_twosum16_avx512
    .section .note.GNU-stack,"",@progbits
