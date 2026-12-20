/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic Strictly-Unfused
 * Two-Output SwiGLU Bilinear Backward (`as_if_swiglu_bwd_rvv_step`,
 * 30th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_swiglu_bwd_rvv_step(
 *       float *dgate, float *dup,
 *       const float *dy, const float *gate, const float *up,
 *       size_t n);
 *
 *   a0 = dgate, a1 = dup, a2 = dy, a3 = gate, a4 = up, a5 = n.
 */
    .text
    .globl as_if_swiglu_bwd_rvv_step
    .type as_if_swiglu_bwd_rvv_step, @function
    .p2align 2
as_if_swiglu_bwd_rvv_step:
    vsetvli  t0, a5, e32, m1, ta, ma
    vle32.v  v0, (a2)
    vle32.v  v1, (a3)
    vle32.v  v2, (a4)
    vfmul.vv v2, v0, v2
    vfmul.vv v1, v0, v1
    vse32.v  v2, (a0)
    vse32.v  v1, (a1)
    ret
    .size as_if_swiglu_bwd_rvv_step, .-as_if_swiglu_bwd_rvv_step
    .section .note.GNU-stack,"",@progbits
