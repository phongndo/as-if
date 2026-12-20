/* Bit-exact ARM64 NEON Strictly-Unfused Deterministic FlashAttention-2 Online Value-Accumulate
 * (`as_if_flash_attn_vacc_neon_loop`, 19th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (AAPCS64):
 *   void as_if_flash_attn_vacc_neon_loop(float *acc, const float *v,
 *                                        size_t n_blocks, float alpha, float prob);
 *
 *   x0 = acc, x1 = v, x2 = n_blocks, s0 = alpha, s1 = prob.
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_flash_attn_vacc_neon_loop
    .p2align 2
_as_if_flash_attn_vacc_neon_loop:
#else
    .text
    .globl as_if_flash_attn_vacc_neon_loop
    .type as_if_flash_attn_vacc_neon_loop, @function
    .p2align 2
as_if_flash_attn_vacc_neon_loop:
#endif
    cbz     x2, .Lfav_done
    dup     v2.4s, v0.s[0]
    dup     v3.4s, v1.s[0]
.Lfav_loop:
    ldr     q0, [x0]
    ldr     q1, [x1], #16
    fmul    v0.4s, v2.4s, v0.4s
    fmul    v1.4s, v3.4s, v1.4s
    fadd    v0.4s, v0.4s, v1.4s
    str     q0, [x0], #16
    subs    x2, x2, #1
    b.ne    .Lfav_loop
.Lfav_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_flash_attn_vacc_neon_loop_end
_as_if_flash_attn_vacc_neon_loop_end:
#else
    .globl as_if_flash_attn_vacc_neon_loop_end
as_if_flash_attn_vacc_neon_loop_end:
    .size as_if_flash_attn_vacc_neon_loop, .-as_if_flash_attn_vacc_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
