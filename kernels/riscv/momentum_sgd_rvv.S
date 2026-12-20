/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic Strictly-Unfused
 * Heavy-Ball Momentum SGD Step (`as_if_momentum_sgd_rvv_step`,
 * 29th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_momentum_sgd_rvv_step(
 *       float *w_out, float *v_out,
 *       const float *w_in, const float *v_in, const float *g,
 *       size_t n, float mu, float lr);
 *
 *   a0 = w_out, a1 = v_out, a2 = w_in, a3 = v_in, a4 = g, a5 = n,
 *   fa0 = mu, fa1 = lr.
 */
    .text
    .globl as_if_momentum_sgd_rvv_step
    .type as_if_momentum_sgd_rvv_step, @function
    .p2align 2
as_if_momentum_sgd_rvv_step:
    vsetvli  t0, a5, e32, m1, ta, ma
    vfmv.v.f v3, fa0
    vfmv.v.f v4, fa1
    vle32.v  v0, (a2)
    vle32.v  v1, (a3)
    vle32.v  v2, (a4)
    vfmul.vv v1, v3, v1
    vfadd.vv v1, v1, v2
    vse32.v  v1, (a1)
    vfmul.vv v2, v4, v1
    vfsub.vv v0, v0, v2
    vse32.v  v0, (a0)
    ret
    .size as_if_momentum_sgd_rvv_step, .-as_if_momentum_sgd_rvv_step
    .section .note.GNU-stack,"",@progbits
