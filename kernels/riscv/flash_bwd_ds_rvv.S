/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic FlashAttention-2 Backward dS Gradient Step.
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_flash_bwd_ds_rvv_step(float *ds, const float *p, const float *dp, size_t n, float di);
 *
 *   a0 = ds, a1 = p, a2 = dp, a3 = n, fa0 = di
 *
 * Byte proof: AsIf/RISCV/FlashBwdDSRVV.lean. Lane equality with the AVX-512 and NEON
 * kernels assumes finite operands and intermediates (docs/cross-audit.md).
 */
    .text
    .globl as_if_flash_bwd_ds_rvv_step
    .type as_if_flash_bwd_ds_rvv_step, @function
    .p2align 2
as_if_flash_bwd_ds_rvv_step:
    vsetvli  t0, a3, e32, m1, ta, ma
    vle32.v  v0, (a1)
    vle32.v  v1, (a2)
    vfmv.v.f v2, fa0
    vfsub.vv v1, v1, v2
    vfmul.vv v0, v0, v1
    vse32.v  v0, (a0)
    ret
    .size as_if_flash_bwd_ds_rvv_step, .-as_if_flash_bwd_ds_rvv_step
    .section .note.GNU-stack,"",@progbits
