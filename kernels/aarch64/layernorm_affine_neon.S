/* Bit-exact ARM64 NEON LayerNorm Pass-3 Exact Affine Normalization Loop
 * (`as_if_ln_affine_neon_loop`), completing all 3 passes of LayerNorm in decoded raw ELF!
 *
 * Signature (AAPCS64):
 *   void as_if_ln_affine_neon_loop(float *out, const float *x, const float *gamma,
 *                                  const float *beta, size_t n_blocks,
 *                                  float mu, float inv_std);
 *
 *   x0 = out, x1 = x, x2 = gamma, x3 = beta, x4 = n_blocks (4 floats/block),
 *   s0 = mu, s1 = inv_std.
 *   Uses only caller-saved v0..v5 (preserves all AAPCS64 v8..v15 and x19..x29).
 *
 * Computes strictly unfused (no FMA contraction on `* gamma + beta`):
 *   out[k] = fadd32(fmul32(fmul32(fsub32(x[k], mu), inv_std), gamma[k]), beta[k])
 *
 * Decoded from raw bytes in `AsIf/AArch64/LayerNormAffineNEON.lean` and proved
 * bit-identical to x86-64 AVX-512F and RISC-V RVV 1.0 VLA.
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_ln_affine_neon_loop
    .p2align 2
_as_if_ln_affine_neon_loop:
#else
    .text
    .globl as_if_ln_affine_neon_loop
    .type as_if_ln_affine_neon_loop, @function
    .p2align 2
as_if_ln_affine_neon_loop:
#endif
    cbz     x4, .Lln_aff_done
    dup     v4.4s, v0.s[0]
    dup     v5.4s, v1.s[0]
.Lln_aff_loop:
    ldr     q0, [x1], #16
    ldr     q1, [x2], #16
    ldr     q2, [x3], #16
    fsub    v0.4s, v0.4s, v4.4s
    fmul    v0.4s, v0.4s, v5.4s
    fmul    v0.4s, v0.4s, v1.4s
    fadd    v0.4s, v0.4s, v2.4s
    str     q0, [x0], #16
    subs    x4, x4, #1
    b.ne    .Lln_aff_loop
.Lln_aff_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_ln_affine_neon_loop_end
_as_if_ln_affine_neon_loop_end:
#else
    .globl as_if_ln_affine_neon_loop_end
as_if_ln_affine_neon_loop_end:
    .size as_if_ln_affine_neon_loop, .-as_if_ln_affine_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
