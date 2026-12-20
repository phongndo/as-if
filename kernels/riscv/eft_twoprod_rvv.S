/* TwoProductFMA, one e32,m1 step, LP64D, hardware-selected active length.
 *   void as_if_eft_twoprod_rvv_step(float *p_out, float *e_out, const float *a, const float *b, size_t n);
 *
 * For finite inputs, a finite product p, round-to-nearest ties-to-even
 * and gradual underflow, e = fma(a,b,-p) recovers the error exactly
 * iff a*b is an integer multiple of the least subnormal. Otherwise
 * p+e is the nearest such multiple, with ties to even.
 * See docs/product-errors.md and AsIf/Optimizations/TwoProdExecution.lean.
 */
    .text
    .globl as_if_eft_twoprod_rvv_step
    .type as_if_eft_twoprod_rvv_step, @function
    .p2align 2
as_if_eft_twoprod_rvv_step:
    vsetvli    t0, a4, e32, m1, ta, ma
    vle32.v    v0, (a2)
    vle32.v    v1, (a3)
    vfmul.vv   v2, v0, v1
    vfsgnjn.vv v3, v2, v2
    vfmacc.vv  v3, v0, v1
    vse32.v    v2, (a0)
    vse32.v    v3, (a1)
    ret
    .size as_if_eft_twoprod_rvv_step, .-as_if_eft_twoprod_rvv_step
    .section .note.GNU-stack,"",@progbits
