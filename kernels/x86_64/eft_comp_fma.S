/* 16-wide AVX-512F Ogita-Rump-Oishi Dot2 Compensated Multiply-Accumulate Step
 * (`as_if_eft_comp_fma16_avx512`, 34th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_eft_comp_fma16_avx512(float *s_io, float *c_io, const float *a, const float *b);
 *
 *   rdi = s_io (16 floats, in-place primary accumulator s <- h)
 *   rsi = c_io (16 floats, in-place error accumulator c <- c + (pi + sig))
 *   rdx = a    (16 floats)
 *   rcx = b    (16 floats)
 *
 * Exact Ogita-Rump-Oishi compensated FMA step (10 FP ops, 0 FP64):
 *   (p, pi)  = TwoProd(a, b)      [hardware FMA: p = fl(a*b), pi = fma(a, b, -p)]
 *   (h, sig) = TwoSum(s, p)       [Knuth 6-op exact TwoSum, non-reassociated]
 *   c_out    = c + (pi + sig)
 *   s_out    = h
 *
 * Decoded from raw ELF bytes in `AsIf/X86/EFTCompFMA.lean` and proved bit-identical to
 * ARM64 NEON (`AsIf/AArch64/EFTCompFMANEON.lean`) and RISC-V RVV 1.0 (`AsIf/RISCV/EFTCompFMARVV.lean`).
 */
    .text
    .globl as_if_eft_comp_fma16_avx512
    .type as_if_eft_comp_fma16_avx512, @function
    .p2align 4
as_if_eft_comp_fma16_avx512:
    vmovups     (%rdx), %zmm0
    vmovups     (%rcx), %zmm1
    vmovups     (%rdi), %zmm2
    vmovups     (%rsi), %zmm3
    vmulps      %zmm1, %zmm0, %zmm4
    vmovaps     %zmm4, %zmm5
    vfmsub231ps %zmm1, %zmm0, %zmm5
    vaddps      %zmm4, %zmm2, %zmm0
    vsubps      %zmm2, %zmm0, %zmm1
    vsubps      %zmm1, %zmm0, %zmm6
    vsubps      %zmm6, %zmm2, %zmm2
    vsubps      %zmm1, %zmm4, %zmm4
    vaddps      %zmm4, %zmm2, %zmm2
    vaddps      %zmm2, %zmm5, %zmm5
    vaddps      %zmm5, %zmm3, %zmm3
    vmovups     %zmm0, (%rdi)
    vmovups     %zmm3, (%rsi)
    vzeroupper
    ret
    .globl as_if_eft_comp_fma16_avx512_end
as_if_eft_comp_fma16_avx512_end:
    .size as_if_eft_comp_fma16_avx512, .-as_if_eft_comp_fma16_avx512
    .section .note.GNU-stack,"",@progbits
