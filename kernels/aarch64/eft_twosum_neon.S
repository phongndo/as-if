/* Knuth TwoSum with v = RN(s - a) after s = RN(a + b).
 *   void as_if_eft_twosum_neon_loop(float *s_out, float *e_out, const float *a, const float *b, size_t n_vec4);
 *
 * For finite binary32 operands, gradual underflow and nearest-even,
 * the error is exact if s and v are both finite. For the exceptional
 * inputs with finite s and infinite v, the error is a quiet NaN.
 * See docs/addition-errors.md and AsIf/Optimizations/TwoSumExecution.lean.
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_eft_twosum_neon_loop
    .p2align 2
_as_if_eft_twosum_neon_loop:
#else
    .text
    .globl as_if_eft_twosum_neon_loop
    .type as_if_eft_twosum_neon_loop, @function
    .p2align 2
as_if_eft_twosum_neon_loop:
#endif
    cbz  x4, .Ltwosum_done
.Ltwosum_loop:
    ldr  q0, [x2], #16
    ldr  q1, [x3], #16
    fadd v2.4s, v0.4s, v1.4s
    fsub v3.4s, v2.4s, v0.4s
    fsub v4.4s, v2.4s, v3.4s
    fsub v0.4s, v0.4s, v4.4s
    fsub v1.4s, v1.4s, v3.4s
    fadd v0.4s, v0.4s, v1.4s
    str  q2, [x0], #16
    str  q0, [x1], #16
    subs x4, x4, #1
    b.ne .Ltwosum_loop
.Ltwosum_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_eft_twosum_neon_loop_end
_as_if_eft_twosum_neon_loop_end:
#else
    .globl as_if_eft_twosum_neon_loop_end
as_if_eft_twosum_neon_loop_end:
    .size as_if_eft_twosum_neon_loop, .-as_if_eft_twosum_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
