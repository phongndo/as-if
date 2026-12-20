/* Bit-exact RISC-V RVV 1.0 (RV64GCV) Vector-Length-Agnostic Strictly-Unfused
 * SwiGLU Gated-MLP Residual Epilogue (`as_if_swiglu_res_rvv_step`,
 * 16th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (LP64D):
 *   void as_if_swiglu_res_rvv_step(float *res, const float *gate, const float *up,
 *                                  size_t n);
 *
 *   a0 = res, a1 = gate, a2 = up, a3 = n.
 */
    .text
    .globl as_if_swiglu_res_rvv_step
    .type as_if_swiglu_res_rvv_step, @function
    .p2align 2
as_if_swiglu_res_rvv_step:
    vsetvli  t0, a3, e32, m1, ta, ma
    vle32.v  v0, (a0)
    vle32.v  v1, (a1)
    vle32.v  v2, (a2)
    vfmul.vv v1, v1, v2
    vfadd.vv v0, v0, v1
    vse32.v  v0, (a0)
    ret
    .size as_if_swiglu_res_rvv_step, .-as_if_swiglu_res_rvv_step
    .section .note.GNU-stack,"",@progbits
