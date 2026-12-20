/* 16-wide AVX-512F Pure-FP32 48-Bit Double-Float Division (`as_if_df_div16_avx512`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_df_div16_avx512(float *xh_io, float *xl_io, const float *yh, const float *yl);
 *
 * Exact 8-FP-op hardware-FMA Markstein double-float division:
 *   q1 = xh / yh
 *   r0 = fnmadd(q1, yh, xh)   (= fma(-q1, yh, xh))
 *   r1 = r0 + xl
 *   r2 = fnmadd(q1, yl, r1)   (= fma(-q1, yl, r1))
 *   q2 = r2 / yh
 *   qh = q1 + q2
 *   ql = q2 - (qh - q1)
 *
 * Completes the FULL 3-ISA Raw-ELF Double-Float Field `{EFT2Sum, EFT2Prod, EFTCompFMA, DFAdd, DFMul, DFDiv}`!
 */
    .text
    .globl as_if_df_div16_avx512
    .type as_if_df_div16_avx512, @function
    .p2align 4
as_if_df_div16_avx512:
    vmovups      (%rdi), %zmm0
    vmovups      (%rsi), %zmm1
    vmovups      (%rdx), %zmm2
    vmovups      (%rcx), %zmm3
    vdivps       %zmm2, %zmm0, %zmm4
    vfnmadd231ps %zmm2, %zmm4, %zmm0
    vaddps       %zmm1, %zmm0, %zmm0
    vfnmadd231ps %zmm3, %zmm4, %zmm0
    vdivps       %zmm2, %zmm0, %zmm5
    vaddps       %zmm5, %zmm4, %zmm0
    vsubps       %zmm4, %zmm0, %zmm1
    vsubps       %zmm1, %zmm5, %zmm1
    vmovups      %zmm0, (%rdi)
    vmovups      %zmm1, (%rsi)
    vzeroupper
    ret
    .globl as_if_df_div16_avx512_end
as_if_df_div16_avx512_end:
    .size as_if_df_div16_avx512, .-as_if_df_div16_avx512
    .section .note.GNU-stack,"",@progbits
