/* 16-wide AVX-512F Unfused Triangular Solve / Cholesky Row-Update
 * (`as_if_trsm_update16_avx512`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_trsm_update16_avx512(float *a, const float *b, float scale);
 *
 *   rdi = a (16 floats, updated in-place), rsi = b (16 floats), xmm0 = scale
 *
 * Computes without FMA contraction:
 *   a[k] = fsub32(a[k], fmul32(scale, b[k]))
 *
 * Byte proof: AsIf/X86/TRSMUpdate.lean. Lane equality with the NEON and RVV
 * kernels assumes finite operands and intermediates (docs/cross-audit.md).
 */
    .text
    .globl as_if_trsm_update16_avx512
    .type as_if_trsm_update16_avx512, @function
    .p2align 4
as_if_trsm_update16_avx512:
    vbroadcastss %xmm0, %zmm2
    vmovups      (%rdi), %zmm0
    vmovups      (%rsi), %zmm1
    vmulps       %zmm1, %zmm2, %zmm1
    vsubps       %zmm1, %zmm0, %zmm0
    vmovups      %zmm0, (%rdi)
    vzeroupper
    ret
    .globl as_if_trsm_update16_avx512_end
as_if_trsm_update16_avx512_end:
    .size as_if_trsm_update16_avx512, .-as_if_trsm_update16_avx512
    .section .note.GNU-stack,"",@progbits
