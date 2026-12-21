/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic Double-Float Addition
 * (`as_if_df_add_rvv_step`).
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_df_add_rvv_step(float *sh_io, float *sl_io, const float *yh, const float *yl, size_t n);
 *
 *   a0 = sh_io (in-place high part: xh -> sh for vl = min(n, vlmax))
 *   a1 = sl_io (in-place low part:  xl -> sl for vl = min(n, vlmax))
 *   a2 = yh
 *   a3 = yl
 *   a4 = n     (active element count; any VLEN >= 128)
 *
 * Byte proof: AsIf/RISCV/DFAddRVV.lean. Lane equality with the AVX-512 and NEON
 * kernels assumes finite operands and intermediates (docs/cross-audit.md).
 */
    .text
    .globl as_if_df_add_rvv_step
    .type as_if_df_add_rvv_step, @function
    .p2align 2
as_if_df_add_rvv_step:
    vsetvli  t0, a4, e32, m1, ta, ma
    vle32.v  v0, (a0)
    vle32.v  v1, (a1)
    vle32.v  v2, (a2)
    vle32.v  v3, (a3)
    vfadd.vv v4, v0, v2
    vfsub.vv v5, v4, v0
    vfsub.vv v6, v4, v5
    vfsub.vv v0, v0, v6
    vfsub.vv v2, v2, v5
    vfadd.vv v0, v0, v2
    vfadd.vv v1, v1, v3
    vfadd.vv v0, v0, v1
    vfadd.vv v1, v4, v0
    vfsub.vv v2, v1, v4
    vfsub.vv v0, v0, v2
    vse32.v  v1, (a0)
    vse32.v  v0, (a1)
    ret
    .size as_if_df_add_rvv_step, .-as_if_df_add_rvv_step
    .section .note.GNU-stack,"",@progbits
