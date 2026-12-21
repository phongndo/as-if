/* 16-wide AVX-512F Non-Contracted LayerNorm Pass-3 Exact Affine Normalization
 * (`as_if_ln_affine16_avx512`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_ln_affine16_avx512(float *out, const float *x, const float *gamma,
 *                                 const float *beta, float mu, float inv_std);
 *
 *   rdi = out (16 floats), rsi = x, rdx = gamma, rcx = beta,
 *   xmm0 = mu, xmm1 = inv_std
 *
 * Computes without FMA contraction (separate `* gamma + beta`):
 *   out[k] = fadd32(fmul32(fmul32(fsub32(x[k], mu), inv_std), gamma[k]), beta[k])
 *
 * Byte proof: AsIf/X86/LayerNormAffine.lean. Lane equality with the NEON and RVV
 * kernels assumes finite operands and intermediates (docs/cross-audit.md).
 */
    .text
    .globl as_if_ln_affine16_avx512
    .type as_if_ln_affine16_avx512, @function
    .p2align 4
as_if_ln_affine16_avx512:
    vbroadcastss %xmm0, %zmm4
    vbroadcastss %xmm1, %zmm5
    vmovups      (%rsi), %zmm0
    vmovups      (%rdx), %zmm1
    vmovups      (%rcx), %zmm2
    vsubps       %zmm4, %zmm0, %zmm0
    vmulps       %zmm5, %zmm0, %zmm0
    vmulps       %zmm1, %zmm0, %zmm0
    vaddps       %zmm2, %zmm0, %zmm0
    vmovups      %zmm0, (%rdi)
    vzeroupper
    ret
    .globl as_if_ln_affine16_avx512_end
as_if_ln_affine16_avx512_end:
    .size as_if_ln_affine16_avx512, .-as_if_ln_affine16_avx512
    .section .note.GNU-stack,"",@progbits
