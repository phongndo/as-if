/* Bit-exact ARM64 NEON Strictly-Unfused Deterministic Diffusion CFG / Exact Lerp
 * (`as_if_cfg_lerp_neon_loop`, 20th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (AAPCS64):
 *   void as_if_cfg_lerp_neon_loop(float *dst, const float *uncond, const float *cond,
 *                                 size_t n_blocks, float w);
 *
 *   x0 = dst, x1 = uncond (u), x2 = cond (c), x3 = n_blocks, s0 = w.
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_cfg_lerp_neon_loop
    .p2align 2
_as_if_cfg_lerp_neon_loop:
#else
    .text
    .globl as_if_cfg_lerp_neon_loop
    .type as_if_cfg_lerp_neon_loop, @function
    .p2align 2
as_if_cfg_lerp_neon_loop:
#endif
    cbz     x3, .Lcfg_done
    dup     v2.4s, v0.s[0]
.Lcfg_loop:
    ldr     q0, [x1], #16
    ldr     q1, [x2], #16
    fsub    v1.4s, v1.4s, v0.4s
    fmul    v1.4s, v2.4s, v1.4s
    fadd    v0.4s, v0.4s, v1.4s
    str     q0, [x0], #16
    subs    x3, x3, #1
    b.ne    .Lcfg_loop
.Lcfg_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_cfg_lerp_neon_loop_end
_as_if_cfg_lerp_neon_loop_end:
#else
    .globl as_if_cfg_lerp_neon_loop_end
as_if_cfg_lerp_neon_loop_end:
    .size as_if_cfg_lerp_neon_loop, .-as_if_cfg_lerp_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
