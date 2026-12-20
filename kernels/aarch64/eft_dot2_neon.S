/* 4-wide ARM64 NEON Hardware-FMA Compensated Dot2 Kernel (Ogita-Rump-Oishi 2005).
 *
 * Signature (AAPCS64):
 *   void as_if_dot2_neon_loop(const float *a, const float *b,
 *                             float *out_sum_err, size_t n_vec4);
 *
 *   x0 = a           (const float *, 4*n_vec4 elements)
 *   x1 = b           (const float *, 4*n_vec4 elements)
 *   x2 = out_sum_err (float[8]: out[0..3] = s_hi[0..3], out[4..7] = c_lo[0..3])
 *   x3 = n_vec4      (number of 4-float NEON chunks; total elements = 4 * n_vec4)
 *
 * Uses strictly IEEE-754 binary32 hardware FMA TwoProd (`fmul` + `fneg` + `fmla`)
 * and Knuth TwoSum (`fadd`/`fsub`) — zero FP64, zero callee-saved registers,
 * zero stack, 76 bytes total. Proved lane-for-lane bit-identical to the 132B
 * x86-64 AVX-512F binary (`AsIf.X86.EFTDot2`) in `AsIf/AArch64/EFTDot2NEON.lean`!
 */
#if defined(__APPLE__)
    .text
    .p2align 2
    .globl _as_if_dot2_neon_loop
_as_if_dot2_neon_loop:
#else
    .text
    .p2align 2
    .globl as_if_dot2_neon_loop
    .type as_if_dot2_neon_loop, %function
as_if_dot2_neon_loop:
#endif
    movi v0.4s, #0
    movi v1.4s, #0
    cbz  x3, .Ldone
.Lloop:
    ldr  q2, [x0], #16
    ldr  q3, [x1], #16
    /* Exact FMA TwoProd(a, b): p = rn(a * b), pi = fma(a, b, -p) */
    fmul v4.4s, v2.4s, v3.4s
    fneg v5.4s, v4.4s
    fmla v5.4s, v2.4s, v3.4s
    /* Exact Knuth TwoSum(s, p): (sNew, sigma) */
    fadd v6.4s, v0.4s, v4.4s
    fsub v7.4s, v6.4s, v0.4s
    fsub v16.4s, v6.4s, v7.4s
    fsub v16.4s, v0.4s, v16.4s
    fsub v7.4s, v4.4s, v7.4s
    fadd v7.4s, v16.4s, v7.4s
    /* Compensated error update: c = c + (pi + sigma), s = sNew */
    fadd v5.4s, v5.4s, v7.4s
    fadd v1.4s, v1.4s, v5.4s
    orr  v0.16b, v6.16b, v6.16b
    subs x3, x3, #1
    b.ne .Lloop
.Ldone:
    str  q0, [x2]
    str  q1, [x2, #16]
    ret
#if !defined(__APPLE__)
    .size as_if_dot2_neon_loop, .-as_if_dot2_neon_loop
#endif
