/* 16-wide AVX-512F Hardware-FMA Two-Output Error-Free Multiplication (`as_if_eft_twoprod16_avx512`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_eft_twoprod16_avx512(float *p_out, float *e_out, const float *a, const float *b);
 *
 *   rdi = p_out (16 floats: p = fl(a * b))
 *   rsi = e_out (16 floats: exact rounding error e = fma(a, b, -p) such that p + e = a * b over R!)
 *   rdx = a     (16 floats)
 *   rcx = b     (16 floats)
 *
 * Uses exact hardware FMA (`vmulps` + `vfmsub231ps`), paired with Pillar #32 (`EFT2Sum`) to
 * provide complete 3-ISA raw-ELF double-float EFT foundations.
 * Decoded from raw ELF bytes in `AsIf/X86/EFT2Prod.lean` and proved bit-identical to
 * ARM64 NEON (`AsIf/AArch64/EFT2ProdNEON.lean`) and RISC-V RVV 1.0 (`AsIf/RISCV/EFT2ProdRVV.lean`).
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
