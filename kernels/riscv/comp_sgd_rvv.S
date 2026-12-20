/* Bit-exact RISC-V RVV 1.0 (RV64GCV) Vector-Length-Agnostic Strictly-Unfused
 * Deterministic Compensated SGD Parameter Update (`as_if_comp_sgd_rvv_step`,
 * 12th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (LP64D):
 *   void as_if_comp_sgd_rvv_step(float *w, float *c, const float *g,
 *                                size_t n, float neg_lr);
 *
 *   a0 = w (in-place), a1 = c (in-place), a2 = g, a3 = n, fa0 = neg_lr.
 *
 * For active vl = min(n, vlmax), computes strictly unfused Knuth TwoSum SGD:
 *   delta = fmul32(neg_lr, g[i]); y = fadd32(delta, c[i]);
 *   (w', e) = twoSum32(w[i], y); w[i] := w'; c[i] := e
 */
    .text
    .globl as_if_comp_sgd_rvv_step
    .type as_if_comp_sgd_rvv_step, @function
    .p2align 2
as_if_comp_sgd_rvv_step:
    vsetvli  t0, a3, e32, m1, ta, ma
    vle32.v  v0, (a0)
    vle32.v  v1, (a1)
    vle32.v  v2, (a2)
    vfmv.v.f v7, fa0
    vfmul.vv v2, v7, v2
    vfadd.vv v2, v2, v1
    vfadd.vv v3, v0, v2
    vfsub.vv v4, v3, v0
    vfsub.vv v5, v3, v4
    vfsub.vv v0, v0, v5
    vfsub.vv v2, v2, v4
    vfadd.vv v0, v0, v2
    vse32.v  v3, (a0)
    vse32.v  v0, (a1)
    ret
    .size as_if_comp_sgd_rvv_step, .-as_if_comp_sgd_rvv_step
    .section .note.GNU-stack,"",@progbits
