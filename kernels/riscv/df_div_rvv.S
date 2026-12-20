/* as_if_df_div_rvv_step: VLA RISC-V RVV 1.0 48-bit double-float division
 * Signature (LP64D):
 *   void as_if_df_div_rvv_step(float *xh_io, float *xl_io, const float *yh, const float *yl, size_t n)
 */
    .text
    .globl as_if_df_div_rvv_step
    .type as_if_df_div_rvv_step, @function
    .p2align 2
as_if_df_div_rvv_step:
    vsetvli t0, a4, e32, m1, ta, ma
    vle32.v v0, (a0)               # v0 = xh
    vle32.v v1, (a1)               # v1 = xl
    vle32.v v2, (a2)               # v2 = yh
    vle32.v v3, (a3)               # v3 = yl
    vfdiv.vv v4, v0, v2            # v4 = q1 = xh / yh
    vfneg.v v5, v4                 # v5 = -q1
    vfmacc.vv v0, v5, v2           # v0 = r0 = fma(-q1, yh, xh)
    vfadd.vv v0, v0, v1            # v0 = r1 = r0 + xl
    vfmacc.vv v0, v5, v3           # v0 = r2 = fma(-q1, yl, r1)
    vfdiv.vv v5, v0, v2            # v5 = q2 = r2 / yh
    vfadd.vv v0, v4, v5            # v0 = qh = q1 + q2
    vfsub.vv v1, v0, v4            # v1 = d  = qh - q1
    vfsub.vv v1, v5, v1            # v1 = ql = q2 - d
    vse32.v v0, (a0)               # *xh_io = qh
    vse32.v v1, (a1)               # *xl_io = ql
    ret
    .size as_if_df_div_rvv_step, .-as_if_df_div_rvv_step
