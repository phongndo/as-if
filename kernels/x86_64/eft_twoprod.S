/* TwoProductFMA, 16 lanes, SysV AMD64.
 *   void as_if_eft_twoprod16_avx512(float *p_out, float *e_out, const float *a, const float *b);
 *
 * For finite inputs, a finite product p, round-to-nearest ties-to-even
 * and gradual underflow, e = fma(a,b,-p) recovers the error exactly
 * iff a*b is an integer multiple of the least subnormal. Otherwise
 * p+e is the nearest such multiple, with ties to even.
 * See docs/product-errors.md and AsIf/Optimizations/TwoProdExecution.lean.
 */
    .text
    .globl as_if_eft_twoprod16_avx512
    .type as_if_eft_twoprod16_avx512, @function
    .p2align 4
as_if_eft_twoprod16_avx512:
    vmovups     (%rdx), %zmm0
    vmovups     (%rcx), %zmm1
    vmulps      %zmm1, %zmm0, %zmm2
    vmovaps     %zmm2, %zmm3
    vfmsub231ps %zmm1, %zmm0, %zmm3
    vmovups     %zmm2, (%rdi)
    vmovups     %zmm3, (%rsi)
    vzeroupper
    ret
    .globl as_if_eft_twoprod16_avx512_end
as_if_eft_twoprod16_avx512_end:
    .size as_if_eft_twoprod16_avx512, .-as_if_eft_twoprod16_avx512
    .section .note.GNU-stack,"",@progbits
