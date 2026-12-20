/* 16-wide AVX-512F Non-Contracted Cooley-Tukey Radix-2 FFT Butterfly (`as_if_fft_bfly16_avx512`).
 *
 * Signature (System V AMD64 ABI — uses ALL 6 integer argument registers):
 *   void as_if_fft_bfly16_avx512(float *ar, float *ai, float *br, float *bi,
 *                                const float *wr, const float *wi);
 *
 *   rdi = ar (16 floats, updated in-place: ar' = ar + tr)
 *   rsi = ai (16 floats, updated in-place: ai' = ai + ti)
 *   rdx = br (16 floats, updated in-place: br' = ar - tr)
 *   rcx = bi (16 floats, updated in-place: bi' = ai - ti)
 *   r8  = wr (16 floats, twiddle cosine table)
 *   r9  = wi (16 floats, twiddle sine table)
 *
 *   where tr = (br * wr) - (bi * wi), ti = (br * wi) + (bi * wr), strictly unfused!
 * Decoded from raw ELF bytes in `AsIf/X86/FFTBfly.lean` and proved bit-identical to
 * ARM64 NEON (`AsIf/AArch64/FFTBflyNEON.lean`) and RISC-V RVV 1.0 (`AsIf/RISCV/FFTBflyRVV.lean`).
 */
    .text
    .globl as_if_fft_bfly16_avx512
    .type as_if_fft_bfly16_avx512, @function
    .p2align 4
as_if_fft_bfly16_avx512:
    vmovups (%rdi), %zmm0
    vmovups (%rsi), %zmm1
    vmovups (%rdx), %zmm2
    vmovups (%rcx), %zmm3
    vmovups (%r8),  %zmm4
    vmovups (%r9),  %zmm5
    vmulps  %zmm4, %zmm2, %zmm6
    vmulps  %zmm5, %zmm3, %zmm7
    vsubps  %zmm7, %zmm6, %zmm6
    vmulps  %zmm5, %zmm2, %zmm7
    vmulps  %zmm4, %zmm3, %zmm8
    vaddps  %zmm8, %zmm7, %zmm7
    vaddps  %zmm6, %zmm0, %zmm2
    vsubps  %zmm6, %zmm0, %zmm0
    vaddps  %zmm7, %zmm1, %zmm3
    vsubps  %zmm7, %zmm1, %zmm1
    vmovups %zmm2, (%rdi)
    vmovups %zmm3, (%rsi)
    vmovups %zmm0, (%rdx)
    vmovups %zmm1, (%rcx)
    vzeroupper
    ret
    .globl as_if_fft_bfly16_avx512_end
as_if_fft_bfly16_avx512_end:
    .size as_if_fft_bfly16_avx512, .-as_if_fft_bfly16_avx512
    .section .note.GNU-stack,"",@progbits
