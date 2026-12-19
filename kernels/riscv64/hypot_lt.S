/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic (VLA) guarded 2-FMA
 * hypotf(x, y) < r block. Works identically for ANY hardware VLEN / vl.
 * RISC-V LP64D ABI:
 *   a0 = size_t n            (requested elements, capped by vsetvli)
 *   a1 = const float *x      (vl binary32 lanes)
 *   a2 = const float *y      (vl binary32 lanes)
 *   a3 = uint8_t *lt_out     (packed vl-bit mask: 1 if inside & d < 0)
 *   a4 = uint8_t *amb_out    (packed vl-bit mask: 1 if inside & |d| <= eps)
 *   fa0 = float r            (threshold > 0)
 *   fa1 = float neg_cut      (-cut)
 *   fa2 = float eps          (uniform guard > 0)
 *   returns a0 = vl processed.
 */
    .text
    .p2align 2
    .globl as_if_hypotf_lt_rvv
    .type as_if_hypotf_lt_rvv, @function
as_if_hypotf_lt_rvv:
    vsetvli a0, a0, e32, m1, ta, ma
    vle32.v v1, (a1)
    vle32.v v2, (a2)
    vfabs.v v3, v1
    vfabs.v v4, v2
    vmflt.vf v5, v3, fa0
    vmflt.vf v6, v4, fa0
    vmand.mm v5, v5, v6
    vfmv.v.f v7, fa1
    vfmacc.vv v7, v1, v1
    vfmacc.vv v7, v2, v2
    vfabs.v v8, v7
    vmfle.vf v6, v8, fa2
    vmand.mm v6, v6, v5
    fmv.w.x ft0, zero
    vmflt.vf v9, v7, ft0
    vmand.mm v9, v9, v5
    vsm.v v9, (a3)
    vsm.v v6, (a4)
    ret
    .size as_if_hypotf_lt_rvv, .-as_if_hypotf_lt_rvv
    .section .note.GNU-stack,"",@progbits
