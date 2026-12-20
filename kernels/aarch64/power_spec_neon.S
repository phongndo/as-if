/* 4-wide ARM64 NEON Strictly-Unfused Complex Power Spectrum (`as_if_power_spec_neon_loop`).
 *
 * Signature (AAPCS64):
 *   void as_if_power_spec_neon_loop(float *out, const float *re, const float *im, size_t n_vec4);
 *
 *   x0 = out, x1 = re, x2 = im, x3 = n_vec4
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_power_spec_neon_loop
    .p2align 2
_as_if_power_spec_neon_loop:
#else
    .text
    .globl as_if_power_spec_neon_loop
    .type as_if_power_spec_neon_loop, @function
    .p2align 2
as_if_power_spec_neon_loop:
#endif
    cbz  x3, .Lps_done
.Lps_loop:
    ldr  q0, [x1], #16
    ldr  q1, [x2], #16
    fmul v0.4s, v0.4s, v0.4s
    fmul v1.4s, v1.4s, v1.4s
    fadd v0.4s, v0.4s, v1.4s
    str  q0, [x0], #16
    subs x3, x3, #1
    b.ne .Lps_loop
.Lps_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_power_spec_neon_loop_end
_as_if_power_spec_neon_loop_end:
#else
    .globl as_if_power_spec_neon_loop_end
as_if_power_spec_neon_loop_end:
    .size as_if_power_spec_neon_loop, .-as_if_power_spec_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
