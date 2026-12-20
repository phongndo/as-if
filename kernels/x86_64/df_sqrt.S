/* 16-wide AVX-512F Pure-FP32 48-Bit Double-Float Square Root (`as_if_df_sqrt16_avx512`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_df_sqrt16_avx512(float *xh_io, float *xl_io);
 *
 * Exact 7-FP-op hardware-FMA Karp-Markstein double-float square root (xh > 0):
 *   y0 = sqrt(xh)
 *   r0 = fnmadd(y0, y0, xh)   (= fma(-y0, y0, xh), exact residual xh - y0^2)
 *   r1 = r0 + xl
 *   d  = y0 + y0              (= 2 * y0, exact exponent increment)
 *   y1 = r1 / d
 *   sh = y0 + y1
 *   sl = y1 - (sh - y0)
 *
 * Completes the FULL 3-ISA Raw-ELF Algebraic Double-Float Core
 * `{EFT2Sum, EFT2Prod, EFTCompFMA, DFAdd, DFMul, DFDiv, DFSqrt}`!
 */
    .text
    .globl as_if_df_sqrt16_avx512
    .type as_if_df_sqrt16_avx512, @function
    .p2align 4
as_if_df_sqrt16_avx512:
    vmovups      (%rdi), %zmm0
    vmovups      (%rsi), %zmm1
    vsqrtps      %zmm0, %zmm2
    vfnmadd231ps %zmm2, %zmm2, %zmm0
    vaddps       %zmm1, %zmm0, %zmm0
    vaddps       %zmm2, %zmm2, %zmm3
    vdivps       %zmm3, %zmm0, %zmm3
    vaddps       %zmm3, %zmm2, %zmm0
    vsubps       %zmm2, %zmm0, %zmm1
    vsubps       %zmm1, %zmm3, %zmm1
    vmovups      %zmm0, (%rdi)
    vmovups      %zmm1, (%rsi)
    vzeroupper
    ret
    .globl as_if_df_sqrt16_avx512_end
as_if_df_sqrt16_avx512_end:
    .size as_if_df_sqrt16_avx512, .-as_if_df_sqrt16_avx512
    .section .note.GNU-stack,"",@progbits
