/* as_if_df_rsqrt_rvv_step: VLA RISC-V RVV 1.0 48-bit double-float scaled rsqrt
 * Signature (LP64D):
 *   void as_if_df_rsqrt_rvv_step(float *xh_io, float *xl_io, size_t n, float scale)
 */
    .text
    .globl as_if_df_rsqrt_rvv_step
    .type as_if_df_rsqrt_rvv_step, @function
    .p2align 2
as_if_df_rsqrt_rvv_step:
    vsetvli   t0, a2, e32, m1, ta, ma
    vfmv.v.f  v4, fa0
    vle32.v   v0, (a0)
    vle32.v   v1, (a1)
    vfsqrt.v  v2, v0
    vfneg.v   v3, v2
    vfmacc.vv v0, v3, v2
    vfadd.vv  v0, v0, v1
    vfadd.vv  v3, v2, v2
    vfdiv.vv  v3, v0, v3
    vfdiv.vv  v5, v4, v2
    vfneg.v   v6, v5
    vfmacc.vv v4, v6, v2
    vfmacc.vv v4, v6, v3
    vfdiv.vv  v3, v4, v2
    vfadd.vv  v0, v5, v3
    vfsub.vv  v1, v0, v5
    vfsub.vv  v1, v3, v1
    vse32.v   v0, (a0)
    vse32.v   v1, (a1)
    ret
    .size as_if_df_rsqrt_rvv_step, .-as_if_df_rsqrt_rvv_step
