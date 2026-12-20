/* 16-wide AVX-512F Non-Contracted RoPE Complex Rotation (`as_if_rope16_avx512`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_rope16_avx512(float *x0, float *x1, const float *c, const float *s);
 *
 *   rdi = x0 (16 floats, updated in-place: y0 = (x0 * c) - (x1 * s))
 *   rsi = x1 (16 floats, updated in-place: y1 = (x0 * s) + (x1 * c))
 *   rdx = c  (16 floats, cosine table)
 *   rcx = s  (16 floats, sine table)
 *
 * Strictly unfused (`vmulps` + `vsubps` / `vaddps`, NO FMA contraction) per
 * `AsIf.RoPE.rope_fma_vs_mulsub_counterexample`!
 * Decoded from raw ELF bytes in `AsIf/X86/RoPE.lean` and proved bit-identical to
 * ARM64 NEON (`AsIf/AArch64/RoPENEON.lean`) and RISC-V RVV 1.0 (`AsIf/RISCV/RoPERVV.lean`).
 */
    .text
    .globl as_if_rope16_avx512
    .type as_if_rope16_avx512, @function
    .p2align 4
as_if_rope16_avx512:
    vmovups (%rdi), %zmm0
    vmovups (%rsi), %zmm1
    vmovups (%rdx), %zmm2
    vmovups (%rcx), %zmm3
    vmulps  %zmm2, %zmm0, %zmm4
    vmulps  %zmm3, %zmm1, %zmm5
    vsubps  %zmm5, %zmm4, %zmm4
    vmulps  %zmm3, %zmm0, %zmm5
    vmulps  %zmm2, %zmm1, %zmm6
    vaddps  %zmm6, %zmm5, %zmm5
    vmovups %zmm4, (%rdi)
    vmovups %zmm5, (%rsi)
    vzeroupper
    ret
    .globl as_if_rope16_avx512_end
as_if_rope16_avx512_end:
    .size as_if_rope16_avx512, .-as_if_rope16_avx512
    .section .note.GNU-stack,"",@progbits
