/* 16-wide AVX-512F Knuth's Exact Two-Output Error-Free Transformation (`as_if_eft_twosum16_avx512`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_eft_twosum16_avx512(float *s_out, float *e_out, const float *a, const float *b);
 *
 *   rdi = s_out (16 floats: s = fl(a + b))
 *   rsi = e_out (16 floats: exact rounding error e such that s + e = a + b over R!)
 *   rdx = a     (16 floats)
 *   rcx = b     (16 floats)
 *
 * Implements Knuth's exact 6-operation TwoSum:
 *   s  = a + b
 *   bb = s - a
 *   aa = s - bb
 *   da = a - aa
 *   db = b - bb
 *   e  = da + db
 *
 * Strictly non-reassociated raw machine code (defeating `-ffast-math` algebraic cancellation
 * which otherwise collapses `e` identically to 0.0f!).
 * Decoded from raw ELF bytes in `AsIf/X86/EFT2Sum.lean` and proved bit-identical to
 * ARM64 NEON (`AsIf/AArch64/EFT2SumNEON.lean`) and RISC-V RVV 1.0 (`AsIf/RISCV/EFT2SumRVV.lean`).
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
