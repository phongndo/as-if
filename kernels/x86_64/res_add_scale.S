/* 16-wide AVX-512F Fused Pre-Norm Residual Add-and-Scale (`as_if_res_add_scale16_avx512`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_res_add_scale16_avx512(float *y, float *r, const float *x, float s);
 *
 *   rdi  = y (16 floats, scaled output: y[i] = (r[i] + x[i]) * s)
 *   rsi  = r (16 floats, residual stream updated in-place: r'[i] = r[i] + x[i])
 *   rdx  = x (16 floats, sublayer delta)
 *   xmm0 = s (scalar scale factor, e.g. inv_rms or residual gain)
 *
 * No FMA contraction (`vaddps` -> store `r'` -> `vmulps` -> store `y`), refuting distributive
 * `(r*s) + (x*s)` fusion.
 * Byte proof: AsIf/X86/ResAddScale.lean. Lane equality with the NEON and RVV
 * kernels assumes finite operands and intermediates (docs/cross-audit.md).
 */
    .text
    .globl as_if_res_add_scale16_avx512
    .type as_if_res_add_scale16_avx512, @function
    .p2align 4
as_if_res_add_scale16_avx512:
    vbroadcastss %xmm0, %zmm2
    vmovups      (%rsi), %zmm0
    vmovups      (%rdx), %zmm1
    vaddps       %zmm1, %zmm0, %zmm0
    vmovups      %zmm0, (%rsi)
    vmulps       %zmm2, %zmm0, %zmm0
    vmovups      %zmm0, (%rdi)
    vzeroupper
    ret
    .globl as_if_res_add_scale16_avx512_end
as_if_res_add_scale16_avx512_end:
    .size as_if_res_add_scale16_avx512, .-as_if_res_add_scale16_avx512
    .section .note.GNU-stack,"",@progbits
