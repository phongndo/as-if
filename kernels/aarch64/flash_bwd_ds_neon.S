/* 4-wide ARM64 NEON FlashAttention-2 Backward dS Gradient Loop (`as_if_flash_bwd_ds_neon_loop`).
 *
 * Signature (AAPCS64):
 *   void as_if_flash_bwd_ds_neon_loop(float *ds, const float *p, const float *dp, size_t n_vec4, float di);
 *
 *   x0 = ds, x1 = p, x2 = dp, x3 = n_vec4, s0 = di
 *
 * Decoded from raw bytes in `AsIf/AArch64/FlashBwdDSNEON.lean` and proved bit-identical to
 * x86-64 AVX-512F (`AsIf/X86/FlashBwdDS.lean`) and RISC-V RVV 1.0 (`AsIf/RISCV/FlashBwdDSRVV.lean`).
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_flash_bwd_ds_neon_loop
    .p2align 2
_as_if_flash_bwd_ds_neon_loop:
#else
    .text
    .globl as_if_flash_bwd_ds_neon_loop
    .type as_if_flash_bwd_ds_neon_loop, @function
    .p2align 2
as_if_flash_bwd_ds_neon_loop:
#endif
    cbz  x3, .Lfb_done
    dup  v2.4s, v0.s[0]
.Lfb_loop:
    ldr  q0, [x1], #16
    ldr  q1, [x2], #16
    fsub v1.4s, v1.4s, v2.4s
    fmul v0.4s, v0.4s, v1.4s
    str  q0, [x0], #16
    subs x3, x3, #1
    b.ne .Lfb_loop
.Lfb_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_flash_bwd_ds_neon_loop_end
_as_if_flash_bwd_ds_neon_loop_end:
#else
    .globl as_if_flash_bwd_ds_neon_loop_end
as_if_flash_bwd_ds_neon_loop_end:
    .size as_if_flash_bwd_ds_neon_loop, .-as_if_flash_bwd_ds_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
