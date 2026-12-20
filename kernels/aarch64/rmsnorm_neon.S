/* 4-wide ARM64 NEON RMSNorm Pass-2 Scale Loop (`out[i] = (x[i] * inv_rms) * w[i]`).
 *
 * Signature (AAPCS64):
 *   void as_if_rmsnorm_scale_neon_loop(float *out, const float *x, const float *w,
 *                                      size_t n_vec4, float inv_rms);
 *
 *   x0 = out     (float *, 4*n_vec4 elements)
 *   x1 = x       (const float *, 4*n_vec4 elements)
 *   x2 = w       (const float *, 4*n_vec4 elements)
 *   x3 = n_vec4  (number of 4-float NEON vectors)
 *   s0 = inv_rms (broadcast to v4.4s)
 *
 * 40 bytes total, zero FP64, zero stack, zero callee-saved registers touched.
 * Decoded from raw bytes and proved lane-for-lane bit-identical to x86-64 AVX-512F
 * (`AsIf.X86.RMSNorm`) and RISC-V RVV 1.0 (`AsIf.RISCV.RMSNormRVV`)!
 */
#if defined(__APPLE__)
    .text
    .p2align 2
    .globl _as_if_rmsnorm_scale_neon_loop
_as_if_rmsnorm_scale_neon_loop:
#else
    .text
    .p2align 2
    .globl as_if_rmsnorm_scale_neon_loop
    .type as_if_rmsnorm_scale_neon_loop, %function
as_if_rmsnorm_scale_neon_loop:
#endif
    dup  v4.4s, v0.s[0]
    cbz  x3, .Ldone
.Lloop:
    ldr  q1, [x1], #16
    ldr  q2, [x2], #16
    fmul v1.4s, v1.4s, v4.4s
    fmul v1.4s, v1.4s, v2.4s
    str  q1, [x0], #16
    subs x3, x3, #1
    b.ne .Lloop
.Ldone:
    ret
#if !defined(__APPLE__)
    .size as_if_rmsnorm_scale_neon_loop, .-as_if_rmsnorm_scale_neon_loop
#endif

/* 4-wide ARM64 NEON RMSNorm Pass-1 Sum-of-Squares Loop (`acc[i] = fma(x[i], x[i], acc[i])`).
 *
 * Signature (AAPCS64):
 *   void as_if_rmsnorm_sq_neon_loop(float acc[4], const float *x, size_t n_blocks);
 *
 *   x0 = acc      (float[4], updated in-place)
 *   x1 = x        (const float *, 4*n_blocks elements)
 *   x2 = n_blocks (number of 4-float NEON vectors)
 *
 * 32 bytes total! Decoded from raw ELF/Mach-O bytes and proved lane-for-lane
 * bit-identical to x86-64 AVX-512F (`AsIf.X86.RMSNorm.bytesSq32`, 73 B) and
 * RISC-V RVV 1.0 VLA (`AsIf.RISCV.RMSNormRVV.bytesSq`, 22 B)!
 */
#if defined(__APPLE__)
    .p2align 2
    .globl _as_if_rmsnorm_sq_neon_loop
_as_if_rmsnorm_sq_neon_loop:
#else
    .p2align 2
    .globl as_if_rmsnorm_sq_neon_loop
    .type as_if_rmsnorm_sq_neon_loop, %function
as_if_rmsnorm_sq_neon_loop:
#endif
    cbz  x2, .Lsq_done
    ldr  q0, [x0]
.Lsq_loop:
    ldr  q1, [x1], #16
    fmla v0.4s, v1.4s, v1.4s
    subs x2, x2, #1
    b.ne .Lsq_loop
    str  q0, [x0]
.Lsq_done:
    ret
#if !defined(__APPLE__)
    .size as_if_rmsnorm_sq_neon_loop, .-as_if_rmsnorm_sq_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
