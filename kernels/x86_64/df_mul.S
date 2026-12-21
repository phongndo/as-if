/* 16-wide AVX-512F Double-Float Multiplication (`as_if_df_mul16_avx512`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_df_mul16_avx512(float *ph_io, float *pl_io, const float *yh, const float *yl);
 *
 *   rdi = ph_io (16 floats in/out: xh -> ph)
 *   rsi = pl_io (16 floats in/out: xl -> pl)
 *   rdx = yh    (16 floats)
 *   rcx = yl    (16 floats)
 *
 * Double-word product with three fused operations, 7 operations in this order:
 *   p  = fl(xh * yh)
 *   e  = fma(xh, yh, -p)           [TwoProd exact rounding error]
 *   e  = fma(xh, yl, e)            [cross term xh * yl]
 *   e  = fma(xl, yh, e)            [cross term xl * yh]
 *   ph = fl(p + e)                 [FastTwoSum high]
 *   pl = fl(e - fl(ph - p))        [FastTwoSum low]
 * Byte proof: AsIf/X86/DFMul.lean. Lane equality with the NEON and RVV
 * kernels assumes finite operands and intermediates (docs/cross-audit.md).
 */
    .text
    .globl as_if_df_mul16_avx512
    .type as_if_df_mul16_avx512, @function
    .p2align 4
as_if_df_mul16_avx512:
    vmovups     (%rdi), %zmm0          /* z0 = xh */
    vmovups     (%rsi), %zmm1          /* z1 = xl */
    vmovups     (%rdx), %zmm2          /* z2 = yh */
    vmovups     (%rcx), %zmm3          /* z3 = yl */
    vmulps      %zmm2, %zmm0, %zmm4    /* z4 = p = xh * yh */
    vmovaps     %zmm4, %zmm5           /* z5 = p */
    vfmsub231ps %zmm2, %zmm0, %zmm5    /* z5 = e0 = fma(xh, yh, -p) */
    vfmadd231ps %zmm3, %zmm0, %zmm5    /* z5 = e1 = fma(xh, yl, e0) */
    vfmadd231ps %zmm2, %zmm1, %zmm5    /* z5 = e2 = fma(xl, yh, e1) */
    vaddps      %zmm5, %zmm4, %zmm0    /* z0 = ph = p + e2 */
    vsubps      %zmm4, %zmm0, %zmm1    /* z1 = ph - p */
    vsubps      %zmm1, %zmm5, %zmm1    /* z1 = pl = e2 - (ph - p) */
    vmovups     %zmm0, (%rdi)
    vmovups     %zmm1, (%rsi)
    vzeroupper
    ret
    .globl as_if_df_mul16_avx512_end
as_if_df_mul16_avx512_end:
    .size as_if_df_mul16_avx512, .-as_if_df_mul16_avx512
    .section .note.GNU-stack,"",@progbits
