/* Bit-exact RISC-V RVV 1.0 (RV64GCV) Vector-Length-Agnostic Strictly-Unfused
 * Diffusion CFG / Exact Lerp (`as_if_cfg_lerp_rvv_step`,
 * 20th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (LP64D):
 *   void as_if_cfg_lerp_rvv_step(float *dst, const float *uncond, const float *cond,
 *                                size_t n, float w);
 *
 *   a0 = dst, a1 = uncond (u), a2 = cond (c), a3 = n, fa0 = w.
 */
    .text
    .globl as_if_cfg_lerp_rvv_step
    .type as_if_cfg_lerp_rvv_step, @function
    .p2align 2
as_if_cfg_lerp_rvv_step:
    vsetvli  t0, a3, e32, m1, ta, ma
    vle32.v  v0, (a1)
    vle32.v  v1, (a2)
    vfmv.v.f v2, fa0
    vfsub.vv v1, v1, v0
    vfmul.vv v1, v2, v1
    vfadd.vv v0, v0, v1
    vse32.v  v0, (a0)
    ret
    .size as_if_cfg_lerp_rvv_step, .-as_if_cfg_lerp_rvv_step
    .section .note.GNU-stack,"",@progbits
