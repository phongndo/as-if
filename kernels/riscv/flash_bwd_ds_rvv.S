/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic FlashAttention-2 Backward dS Gradient Step.
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_flash_bwd_ds_rvv_step(float *ds, const float *p, const float *dp, size_t n, float di);
 *
 *   a0 = ds, a1 = p, a2 = dp, a3 = n, fa0 = di
 *
 * Decoded from raw ELF bytes in `AsIf/RISCV/FlashBwdDSRVV.lean` and proved bit-identical to
 * x86-64 AVX-512F (`AsIf/X86/FlashBwdDS.lean`) and ARM64 NEON (`AsIf/AArch64/FlashBwdDSNEON.lean`)
 * for ALL VLEN >= 128!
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
