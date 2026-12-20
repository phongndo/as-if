/* 4-wide ARM64 NEON Non-Contracted RoPE Complex Rotation Loop (`as_if_rope_neon_loop`).
 *
 * Signature (AAPCS64):
 *   void as_if_rope_neon_loop(float *x0, float *x1, const float *c, const float *s, size_t n_vec4);
 *
 *   x0 = x0     (4*n_vec4 floats, updated in-place: y0 = (x0 * c) - (x1 * s))
 *   x1 = x1     (4*n_vec4 floats, updated in-place: y1 = (x0 * s) + (x1 * c))
 *   x2 = c      (4*n_vec4 floats, cosine table)
 *   x3 = s      (4*n_vec4 floats, sine table)
 *   x4 = n_vec4 (number of 4-float NEON vectors)
 *
 * Strictly unfused (`fmul` + `fsub` / `fadd`, NO FMA contraction)!
 * Decoded from raw bytes in `AsIf/AArch64/RoPENEON.lean` and proved bit-identical to
 * x86-64 AVX-512F (`AsIf/X86/RoPE.lean`) and RISC-V RVV 1.0 (`AsIf/RISCV/RoPERVV.lean`).
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_rope_neon_loop
    .p2align 2
_as_if_rope_neon_loop:
#else
    .text
    .globl as_if_rope_neon_loop
    .type as_if_rope_neon_loop, @function
    .p2align 2
as_if_rope_neon_loop:
#endif
    cbz  x4, .Lrope_done
.Lrope_loop:
    ldr  q0, [x0]
    ldr  q1, [x1]
    ldr  q2, [x2], #16
    ldr  q3, [x3], #16
    fmul v4.4s, v0.4s, v2.4s
    fmul v5.4s, v1.4s, v3.4s
    fsub v4.4s, v4.4s, v5.4s
    fmul v5.4s, v0.4s, v3.4s
    fmul v6.4s, v1.4s, v2.4s
    fadd v5.4s, v5.4s, v6.4s
    str  q4, [x0], #16
    str  q5, [x1], #16
    subs x4, x4, #1
    b.ne .Lrope_loop
.Lrope_done:
    ret
#if !defined(__APPLE__)
    .size as_if_rope_neon_loop, .-as_if_rope_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
