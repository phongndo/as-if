/* Magnitude-ordered FastTwoSum, AVX-512F + DQ, SysV x86-64.
 * void as_if_eft_twosum_abs16_avx512(float *s, float *e, const float *a, const float *b);
 * For finite inputs with finite nearest-even sum, gradual underflow
 * and masked exceptions. The real error is exact, including when
 * ordinary TwoSum overflows internally. Zero error may have either sign.
 * Both loads precede the stores. Output blocks must be disjoint.
 */
    .text
    .globl as_if_eft_twosum_abs16_avx512
    .type as_if_eft_twosum_abs16_avx512, @function
    .p2align 4
as_if_eft_twosum_abs16_avx512:
    vmovups (%rdx), %zmm0
    vmovups (%rcx), %zmm1
    vaddps  %zmm1, %zmm0, %zmm2
    vrangeps $7, %zmm1, %zmm0, %zmm3
    vrangeps $6, %zmm1, %zmm0, %zmm4
    vsubps  %zmm3, %zmm2, %zmm3
    vsubps  %zmm3, %zmm4, %zmm0
    vmovups %zmm2, (%rdi)
    vmovups %zmm0, (%rsi)
    vzeroupper
    ret
    .globl as_if_eft_twosum_abs16_avx512_end
as_if_eft_twosum_abs16_avx512_end:
    .size as_if_eft_twosum_abs16_avx512, .-as_if_eft_twosum_abs16_avx512
    .section .note.GNU-stack,"",@progbits
