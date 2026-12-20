/* 16-wide AVX-512F Pure-FP32 Double-Float Addition (`as_if_df_add16_avx512`, Pillar #35!).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_df_add16_avx512(float *sh_io, float *sl_io, const float *yh, const float *yl);
 *
 *   rdi = sh_io (16 floats, in-place high part: xh -> sh)
 *   rsi = sl_io (16 floats, in-place low part:  xl -> sl)
 *   rdx = yh    (16 floats, addend high part)
 *   rcx = yl    (16 floats, addend low part)
 *
 * Exact non-reassociated 10-FP-op IEEE-754 Double-Float Addition (48-bit precision, 0 FP64):
 *   s   = xh + yh              [Knuth TwoSum(xh, yh) = (s, e)]
 *   v   = s - xh
 *   xh' = s - v
 *   e   = (xh - xh') + (yh - v)
 *   t   = e + (xl + yl)
 *   sh  = s + t                [FastTwoSum(s, t) = (sh, sl)]
 *   sl  = t - (sh - s)
 *
 * Decoded from raw ELF bytes in `AsIf/X86/DFAdd.lean` and proved bit-identical to
 * ARM64 NEON (`AsIf/AArch64/DFAddNEON.lean`) and RISC-V RVV 1.0 (`AsIf/RISCV/DFAddRVV.lean`).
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
