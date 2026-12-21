/* 16-wide AVX-512F Double-Float Addition (`as_if_df_add16_avx512`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_df_add16_avx512(float *sh_io, float *sl_io, const float *yh, const float *yl);
 *
 *   rdi = sh_io (16 floats, in-place high part: xh -> sh)
 *   rsi = sl_io (16 floats, in-place low part:  xl -> sl)
 *   rdx = yh    (16 floats, addend high part)
 *   rcx = yl    (16 floats, addend low part)
 *
 * Double-word addition, 10 binary32 operations in this order. Relative
 * accuracy falls to that of RN(xl + yl) when xh and yh cancel.
 *   s   = xh + yh              [Knuth TwoSum(xh, yh) = (s, e)]
 *   v   = s - xh
 *   xh' = s - v
 *   e   = (xh - xh') + (yh - v)
 *   t   = e + (xl + yl)
 *   sh  = s + t                [FastTwoSum(s, t) = (sh, sl)]
 *   sl  = t - (sh - s)
 *
 * Byte proof: AsIf/X86/DFAdd.lean. Lane equality with the NEON and RVV
 * kernels assumes finite operands and intermediates (docs/cross-audit.md).
 */
    .text
    .globl as_if_df_add16_avx512
    .type as_if_df_add16_avx512, @function
    .p2align 4
as_if_df_add16_avx512:
    vmovups (%rdi), %zmm0
    vmovups (%rsi), %zmm1
    vmovups (%rdx), %zmm2
    vmovups (%rcx), %zmm3
    vaddps  %zmm2, %zmm0, %zmm4
    vsubps  %zmm0, %zmm4, %zmm5
    vsubps  %zmm5, %zmm4, %zmm6
    vsubps  %zmm6, %zmm0, %zmm0
    vsubps  %zmm5, %zmm2, %zmm2
    vaddps  %zmm2, %zmm0, %zmm0
    vaddps  %zmm3, %zmm1, %zmm1
    vaddps  %zmm1, %zmm0, %zmm0
    vaddps  %zmm0, %zmm4, %zmm1
    vsubps  %zmm4, %zmm1, %zmm2
    vsubps  %zmm2, %zmm0, %zmm0
    vmovups %zmm1, (%rdi)
    vmovups %zmm0, (%rsi)
    vzeroupper
    ret
    .globl as_if_df_add16_avx512_end
as_if_df_add16_avx512_end:
    .size as_if_df_add16_avx512, .-as_if_df_add16_avx512
    .section .note.GNU-stack,"",@progbits
