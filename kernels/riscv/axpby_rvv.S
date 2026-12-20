/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic Strictly-Unfused BLAS Level-1 AXPBY
 * (`as_if_axpby_rvv_step`, 31st Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_axpby_rvv_step(float *dst, const float *x, const float *y,
 *                             size_t n, float alpha, float beta);
 *
 *   a0 = dst, a1 = x, a2 = y, a3 = n, fa0 = alpha, fa1 = beta.
 */
    .text
    .globl as_if_axpby_rvv_step
    .type as_if_axpby_rvv_step, @function
    .p2align 2
as_if_axpby_rvv_step:
    vsetvli  t0, a3, e32, m1, ta, ma
    vfmv.v.f v2, fa0
    vfmv.v.f v3, fa1
    vle32.v  v0, (a1)
    vle32.v  v1, (a2)
    vfmul.vv v0, v2, v0
    vfmul.vv v1, v3, v1
    vfadd.vv v0, v0, v1
    vse32.v  v0, (a0)
    ret
    .size as_if_axpby_rvv_step, .-as_if_axpby_rvv_step
    .section .note.GNU-stack,"",@progbits
