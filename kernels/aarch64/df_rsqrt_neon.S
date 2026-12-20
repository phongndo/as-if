/* 4-wide ARM64 NEON Pure-FP32 48-Bit Double-Float Scaled Reciprocal Square Root
 * (`as_if_df_rsqrt_neon_loop`).
 *
 * Signature (AAPCS64):
 *   void as_if_df_rsqrt_neon_loop(float *xh_io, float *xl_io, size_t n_vec4, float scale);
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_df_rsqrt_neon_loop
    .p2align 2
_as_if_df_rsqrt_neon_loop:
#else
    .text
    .globl as_if_df_rsqrt_neon_loop
    .type as_if_df_rsqrt_neon_loop, @function
    .p2align 2
as_if_df_rsqrt_neon_loop:
#endif
    dup   v6.4s, v0.s[0]
    cbz   x2, .Ldfrsqrt_done
.Ldfrsqrt_loop:
    ldr   q0, [x0]
    ldr   q1, [x1]
    fsqrt v2.4s, v0.4s
    fneg  v3.4s, v2.4s
    fmla  v0.4s, v3.4s, v2.4s
    fadd  v0.4s, v0.4s, v1.4s
    fadd  v3.4s, v2.4s, v2.4s
    fdiv  v3.4s, v0.4s, v3.4s
    fdiv  v5.4s, v6.4s, v2.4s
    fneg  v4.4s, v5.4s
    orr   v0.16b, v6.16b, v6.16b
    fmla  v0.4s, v4.4s, v2.4s
    fmla  v0.4s, v4.4s, v3.4s
    fdiv  v3.4s, v0.4s, v2.4s
    fadd  v0.4s, v5.4s, v3.4s
    fsub  v1.4s, v0.4s, v5.4s
    fsub  v1.4s, v3.4s, v1.4s
    str   q0, [x0], #16
    str   q1, [x1], #16
    subs  x2, x2, #1
    b.ne  .Ldfrsqrt_loop
.Ldfrsqrt_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_df_rsqrt_neon_loop_end
_as_if_df_rsqrt_neon_loop_end:
#else
    .globl as_if_df_rsqrt_neon_loop_end
as_if_df_rsqrt_neon_loop_end:
    .size as_if_df_rsqrt_neon_loop, .-as_if_df_rsqrt_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
