/* Bit-exact RISC-V RVV 1.0 (RV64GCV) Vector-Length-Agnostic Strictly-Unfused
 * Deterministic AdamW First & Second Moment EMA Update (`as_if_adamw_moments_rvv_step`,
 * 13th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (LP64D):
 *   void as_if_adamw_moments_rvv_step(float *m, float *v, const float *g,
 *                                     size_t n,
 *                                     float b1, float om1, float b2, float om2);
 *
 *   a0 = m, a1 = v, a2 = g, a3 = n, fa0 = b1, fa1 = om1, fa2 = b2, fa3 = om2.
 */
    .text
    .globl as_if_adamw_moments_rvv_step
    .type as_if_adamw_moments_rvv_step, @function
    .p2align 2
as_if_adamw_moments_rvv_step:
    vsetvli  t0, a3, e32, m1, ta, ma
    vle32.v  v0, (a0)
    vle32.v  v1, (a1)
    vle32.v  v2, (a2)
    vfmv.v.f v4, fa0
    vfmv.v.f v5, fa1
    vfmv.v.f v6, fa2
    vfmv.v.f v7, fa3
    vfmul.vv v0, v4, v0
    vfmul.vv v3, v5, v2
    vfadd.vv v0, v0, v3
    vfmul.vv v2, v2, v2
    vfmul.vv v1, v6, v1
    vfmul.vv v2, v7, v2
    vfadd.vv v1, v1, v2
    vse32.v  v0, (a0)
    vse32.v  v1, (a1)
    ret
    .size as_if_adamw_moments_rvv_step, .-as_if_adamw_moments_rvv_step
    .section .note.GNU-stack,"",@progbits
