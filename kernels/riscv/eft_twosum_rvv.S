/* Knuth TwoSum with v = RN(s - a) after s = RN(a + b).
 *   void as_if_eft_twosum_rvv_step(float *s_out, float *e_out, const float *a, const float *b, size_t n);
 *
 * For finite binary32 operands, gradual underflow and nearest-even,
 * the error is exact if s and v are both finite. For the exceptional
 * inputs with finite s and infinite v, the error is a quiet NaN.
 * See docs/addition-errors.md and AsIf/Optimizations/TwoSumExecution.lean.
 * n is an AVL request. The number of active lanes may be smaller
 * than min(n,VLMAX) when VLMAX < n < 2*VLMAX.
 */
    .text
    .globl as_if_eft_twosum_rvv_step
    .type as_if_eft_twosum_rvv_step, @function
    .p2align 2
as_if_eft_twosum_rvv_step:
    vsetvli  t0, a4, e32, m1, ta, ma
    vle32.v  v0, (a2)
    vle32.v  v1, (a3)
    vfadd.vv v2, v0, v1
    vfsub.vv v3, v2, v0
    vfsub.vv v4, v2, v3
    vfsub.vv v0, v0, v4
    vfsub.vv v1, v1, v3
    vfadd.vv v0, v0, v1
    vse32.v  v2, (a0)
    vse32.v  v0, (a1)
    ret
    .size as_if_eft_twosum_rvv_step, .-as_if_eft_twosum_rvv_step
    .section .note.GNU-stack,"",@progbits
