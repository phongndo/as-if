/* Bit-exact ARM64 NEON Strictly-Unfused Deterministic AdamW First & Second Moment EMA Loop
 * (`as_if_adamw_moments_neon_loop`, 13th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (AAPCS64):
 *   void as_if_adamw_moments_neon_loop(float *m, float *v, const float *g,
 *                                      size_t n_blocks,
 *                                      float b1, float om1, float b2, float om2);
 *
 *   x0 = m, x1 = v, x2 = g, x3 = n_blocks, s0 = b1, s1 = om1, s2 = b2, s3 = om2.
 *   Uses only caller-saved v0..v7 (preserves all AAPCS64 v8..v15 and x19..x29).
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_adamw_moments_neon_loop
    .p2align 2
_as_if_adamw_moments_neon_loop:
#else
    .text
    .globl as_if_adamw_moments_neon_loop
    .type as_if_adamw_moments_neon_loop, @function
    .p2align 2
as_if_adamw_moments_neon_loop:
#endif
    cbz     x3, .Ladamw_done
    dup     v4.4s, v0.s[0]
    dup     v5.4s, v1.s[0]
    dup     v6.4s, v2.s[0]
    dup     v7.4s, v3.s[0]
.Ladamw_loop:
    ldr     q0, [x0]
    ldr     q1, [x1]
    ldr     q2, [x2], #16
    fmul    v0.4s, v4.4s, v0.4s
    fmul    v3.4s, v5.4s, v2.4s
    fadd    v0.4s, v0.4s, v3.4s
    fmul    v2.4s, v2.4s, v2.4s
    fmul    v1.4s, v6.4s, v1.4s
    fmul    v2.4s, v7.4s, v2.4s
    fadd    v1.4s, v1.4s, v2.4s
    str     q0, [x0], #16
    str     q1, [x1], #16
    subs    x3, x3, #1
    b.ne    .Ladamw_loop
.Ladamw_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_adamw_moments_neon_loop_end
_as_if_adamw_moments_neon_loop_end:
#else
    .globl as_if_adamw_moments_neon_loop_end
as_if_adamw_moments_neon_loop_end:
    .size as_if_adamw_moments_neon_loop, .-as_if_adamw_moments_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
