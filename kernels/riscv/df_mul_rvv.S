/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic Pure-FP32 48-Bit Double-Float Multiplication.
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_df_mul_rvv_step(float *ph_io, float *pl_io, const float *yh, const float *yl, size_t n);
 *
 * Decoded from raw ELF bytes in `AsIf/RISCV/DFMulRVV.lean` and proved bit-identical to
 * x86-64 AVX-512F (`AsIf/X86/DFMul.lean`) and ARM64 NEON (`AsIf/AArch64/DFMulNEON.lean`).
 */
    .text
    .globl as_if_df_mul_rvv_step
    .type as_if_df_mul_rvv_step, @function
    .p2align 2
as_if_df_mul_rvv_step:
    vsetvli    t0, a4, e32, m1, ta, ma
    vle32.v    v0, (a0)
    vle32.v    v1, (a1)
    vle32.v    v2, (a2)
    vle32.v    v3, (a3)
    vfmul.vv   v4, v0, v2
    vfsgnjn.vv v5, v4, v4
    vfmacc.vv  v5, v0, v2
    vfmacc.vv  v5, v0, v3
    vfmacc.vv  v5, v1, v2
    vfadd.vv   v0, v4, v5
    vfsub.vv   v1, v0, v4
    vfsub.vv   v1, v5, v1
    vse32.v    v0, (a0)
    vse32.v    v1, (a1)
    ret
    .size as_if_df_mul_rvv_step, .-as_if_df_mul_rvv_step
    .section .note.GNU-stack,"",@progbits
