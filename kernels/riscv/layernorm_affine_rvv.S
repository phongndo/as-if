/* RISC-V RVV 1.0 (RV64GCV) Vector-Length-Agnostic LayerNorm Pass-3
 * Exact Affine Normalization (`as_if_ln_affine_rvv_step`).
 *
 * Signature (LP64D):
 *   void as_if_ln_affine_rvv_step(float *out, const float *x, const float *gamma,
 *                                 const float *beta, size_t n,
 *                                 float mu, float inv_std);
 *
 *   a0 = out, a1 = x, a2 = gamma, a3 = beta, a4 = n, fa0 = mu, fa1 = inv_std.
 *
 * For the vl <= min(n, VLMAX) that vsetvli returns, computes without FMA contraction:
 *   out[i] = fadd32(fmul32(fmul32(fsub32(x[i], mu), inv_std), gamma[i]), beta[i])
 *
 * Byte proof: AsIf/RISCV/LayerNormAffineRVV.lean. Lane equality with the AVX-512 and NEON
 * kernels assumes finite operands and intermediates (docs/cross-audit.md).
 */
    .text
    .globl as_if_ln_affine_rvv_step
    .type as_if_ln_affine_rvv_step, @function
    .p2align 2
as_if_ln_affine_rvv_step:
    vsetvli  t0, a4, e32, m1, ta, ma
    vle32.v  v0, (a1)
    vle32.v  v1, (a2)
    vle32.v  v2, (a3)
    vfmv.v.f v3, fa0
    vfmv.v.f v4, fa1
    vfsub.vv v0, v0, v3
    vfmul.vv v0, v0, v4
    vfmul.vv v0, v0, v1
    vfadd.vv v0, v0, v2
    vse32.v  v0, (a0)
    ret
    .size as_if_ln_affine_rvv_step, .-as_if_ln_affine_rvv_step
    .section .note.GNU-stack,"",@progbits
