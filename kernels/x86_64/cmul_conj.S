/* 16-wide AVX-512F Non-Contracted Complex Conjugate Multiply (`as_if_cmul_conj16_avx512`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_cmul_conj16_avx512(float *ar, float *ai, const float *br, const float *bi);
 *
 *   rdi = ar (16 floats, updated in-place: ar' = (ar * br) + (ai * bi))
 *   rsi = ai (16 floats, updated in-place: ai' = (ai * br) - (ar * bi))
 *   rdx = br (16 floats, filter real part)
 *   rcx = bi (16 floats, filter imaginary part)
 *
 * Computes (ar + i*ai) * conj(br + i*bi) strictly unfused (NO FMA contraction!),
 * preserving exact Hermitian self-product realness Im(z * conj(z)) == +0.0f.
 * Decoded from raw ELF bytes in `AsIf/X86/CMulConj.lean` and proved bit-identical to
 * ARM64 NEON (`AsIf/AArch64/CMulConjNEON.lean`) and RISC-V RVV 1.0 (`AsIf/RISCV/CMulConjRVV.lean`).
 */
    .text
    .globl as_if_cmul_conj16_avx512
    .type as_if_cmul_conj16_avx512, @function
    .p2align 4
as_if_cmul_conj16_avx512:
    vmovups (%rdi), %zmm0
    vmovups (%rsi), %zmm1
    vmovups (%rdx), %zmm2
    vmovups (%rcx), %zmm3
    vmulps  %zmm2, %zmm0, %zmm4
    vmulps  %zmm3, %zmm1, %zmm5
    vaddps  %zmm5, %zmm4, %zmm4
    vmulps  %zmm2, %zmm1, %zmm5
    vmulps  %zmm3, %zmm0, %zmm6
    vsubps  %zmm6, %zmm5, %zmm5
    vmovups %zmm4, (%rdi)
    vmovups %zmm5, (%rsi)
    vzeroupper
    ret
    .globl as_if_cmul_conj16_avx512_end
as_if_cmul_conj16_avx512_end:
    .size as_if_cmul_conj16_avx512, .-as_if_cmul_conj16_avx512
    .section .note.GNU-stack,"",@progbits
