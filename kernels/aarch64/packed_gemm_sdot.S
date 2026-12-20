/*
 * ARMv8.4-A NEON SDOT 2-Row x 2-Token Register-Tiled Q4_0 x Q8_0 GEMM Microkernel (`as-if`).
 *
 * Signature (AAPCS64 / Apple ARM64 ABI):
 *   void as_if_arm64_sdot_gemm_2x2_block32(
 *       const int8_t *w0,    // x0: 32 signed Q4 weights (row 0, [-8, 7])
 *       const int8_t *w1,    // x1: 32 signed Q4 weights (row 1, [-8, 7])
 *       const int8_t *x0,    // x2: 32 signed Q8 activations (token 0, [-128, 127])
 *       const int8_t *x1,    // x3: 32 signed Q8 activations (token 1, [-128, 127])
 *       int32_t      *out16  // x4: 4 x 4 int32 partial sums [c00, c01, c10, c11]
 *   );
 *
 * Exact 100 bytes decoded and proved in AsIf/AArch64/PackedGemmSDOT.lean:
 *   - Proves exact intDot for all 4 tiles (c00, c01, c10, c11) with zero overflow
 *   - Proves raw-binary B=2 batch invariance vs 4x as_if_arm64_sdot_block32
 *   - Proves cross-ISA equivalence to the decoded 118-byte x86-64 AVX-512 VNNI
 *     2x2 GEMM binary (AsIf.X86.PackedGemmVNNI)
 *   - Live-pinned on physical Apple M5 Pro (`a`)!
 */
    .text
    .globl as_if_arm64_sdot_gemm_2x2_block32
    .globl _as_if_arm64_sdot_gemm_2x2_block32
#if !defined(__APPLE__)
    .type as_if_arm64_sdot_gemm_2x2_block32, @function
#endif
    .p2align 2
as_if_arm64_sdot_gemm_2x2_block32:
_as_if_arm64_sdot_gemm_2x2_block32:
    movi    v0.4s, #0
    movi    v1.4s, #0
    movi    v2.4s, #0
    movi    v3.4s, #0
    ldr     q4, [x0]
    ldr     q5, [x1]
    ldr     q6, [x2]
    ldr     q7, [x3]
    sdot    v0.4s, v4.16b, v6.16b
    sdot    v1.4s, v4.16b, v7.16b
    sdot    v2.4s, v5.16b, v6.16b
    sdot    v3.4s, v5.16b, v7.16b
    ldr     q4, [x0, #16]
    ldr     q5, [x1, #16]
    ldr     q6, [x2, #16]
    ldr     q7, [x3, #16]
    sdot    v0.4s, v4.16b, v6.16b
    sdot    v1.4s, v4.16b, v7.16b
    sdot    v2.4s, v5.16b, v6.16b
    sdot    v3.4s, v5.16b, v7.16b
    str     q0, [x4]
    str     q1, [x4, #16]
    str     q2, [x4, #32]
    str     q3, [x4, #48]
    ret
#if !defined(__APPLE__)
    .size as_if_arm64_sdot_gemm_2x2_block32, .-as_if_arm64_sdot_gemm_2x2_block32
    .section .note.GNU-stack,"",@progbits
#endif
