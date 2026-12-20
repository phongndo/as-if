/* Bit-exact RISC-V RVV 1.0 (RV64GCV) Vector-Length-Agnostic Strictly-Unfused
 * Triangular Solve / Cholesky Row-Update (`as_if_trsm_update_rvv_step`,
 * 11th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (LP64D):
 *   void as_if_trsm_update_rvv_step(float *a, const float *b, size_t n, float scale);
 *
 *   a0 = a (in-place), a1 = b, a2 = n, fa0 = scale.
 *
 * For active vl = min(n, vlmax), computes strictly unfused:
 *   a[i] = fsub32(a[i], fmul32(scale, b[i]))
 */
    .text
    .globl as_if_trsm_update_rvv_step
    .type as_if_trsm_update_rvv_step, @function
    .p2align 2
as_if_trsm_update_rvv_step:
    vsetvli  t0, a2, e32, m1, ta, ma
    vle32.v  v0, (a0)
    vle32.v  v1, (a1)
    vfmv.v.f v2, fa0
    vfmul.vv v1, v2, v1
    vfsub.vv v0, v0, v1
    vse32.v  v0, (a0)
    ret
    .size as_if_trsm_update_rvv_step, .-as_if_trsm_update_rvv_step
    .section .note.GNU-stack,"",@progbits
