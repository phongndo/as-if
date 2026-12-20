/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic Fused Pre-Norm Residual Add-and-Scale Step.
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_res_add_scale_rvv_step(float *y, float *r, const float *x, size_t n, float s);
 *
 *   a0 = y, a1 = r, a2 = x, a3 = n, fa0 = s
 *
 * Decoded from raw ELF bytes in `AsIf/RISCV/ResAddScaleRVV.lean` and proved bit-identical to
 * x86-64 AVX-512F (`AsIf/X86/ResAddScale.lean`) and ARM64 NEON (`AsIf/AArch64/ResAddScaleNEON.lean`)
 * for ALL VLEN >= 128!
 */
    .text
    .globl as_if_res_add_scale_rvv_step
    .type as_if_res_add_scale_rvv_step, @function
    .p2align 2
as_if_res_add_scale_rvv_step:
    vsetvli  t0, a3, e32, m1, ta, ma
    vle32.v  v0, (a1)
    vle32.v  v1, (a2)
    vfmv.v.f v2, fa0
    vfadd.vv v0, v0, v1
    vse32.v  v0, (a1)
    vfmul.vv v0, v0, v2
    vse32.v  v0, (a0)
    ret
    .size as_if_res_add_scale_rvv_step, .-as_if_res_add_scale_rvv_step
    .section .note.GNU-stack,"",@progbits
