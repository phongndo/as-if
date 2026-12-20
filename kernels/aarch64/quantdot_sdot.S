/*
 * ARMv8.4-A NEON SDOT 32-Element Q4_0 x Q8_0 Block Dot-Product Kernel (`as-if`).
 *
 * Signature (AAPCS64 / Apple ARM64 ABI):
 *   void as_if_arm64_sdot_block32(
 *       const int8_t *w,    // x0: 32 signed Q4 weights in [-8, 7]
 *       const int8_t *x,    // x1: 32 signed Q8 activations in [-128, 127]
 *       int32_t      *out4  // x2: 4 int32 partial sums (sum(out4) == intDot(w, x))
 *   );
 *
 * Exact 36 bytes decoded and proved in AsIf/AArch64/QuantDotSDOT.lean, bridged
 * directly to AsIf.X86.QuantDot (raw-ELF x86-64 AVX-512 VNNI) via cross-ISA
 * machine-code equivalence theorem `sdot_eq_vnni_block32`, and live-pinned on
 * physical Apple M5 Pro (`a`).
 */
    .text
    .globl as_if_arm64_sdot_block32
    .globl _as_if_arm64_sdot_block32
#if !defined(__APPLE__)
    .type as_if_arm64_sdot_block32, @function
#endif
    .p2align 2
as_if_arm64_sdot_block32:
_as_if_arm64_sdot_block32:
    movi    v0.4s, #0
    ldr     q1, [x0]
    ldr     q2, [x1]
    sdot    v0.4s, v1.16b, v2.16b
    ldr     q3, [x0, #16]
    ldr     q4, [x1, #16]
    sdot    v0.4s, v3.16b, v4.16b
    str     q0, [x2]
    ret
#if !defined(__APPLE__)
    .size as_if_arm64_sdot_block32, .-as_if_arm64_sdot_block32
    .section .note.GNU-stack,"",@progbits
#endif
