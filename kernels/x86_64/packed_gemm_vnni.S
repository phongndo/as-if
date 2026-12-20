/*
 * Register-Tiled 2-Row x 2-Token AVX-512 VNNI Quantized GEMM Microkernel (`as-if`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_vnni_gemm_2x2_loop(
 *       const uint8_t *w0,   // %rdi: row 0 unsigned (q4+8) bytes (64*n bytes)
 *       const uint8_t *w1,   // %rsi: row 1 unsigned (q4+8) bytes (64*n bytes)
 *       const int8_t  *x0,   // %rdx: tok 0 signed q8 bytes       (64*n bytes)
 *       const int8_t  *x1,   // %rcx: tok 1 signed q8 bytes       (64*n bytes)
 *       int32_t       *out,  // %r8:  4 x 16 int32 lanes (256 B: c00, c01, c10, c11)
 *       uint64_t       n     // %r9:  number of 64-byte chunks
 *   );
 *
 * Reuses each 64-byte weight load (zmm4 = W0, zmm5 = W1) across BOTH tokens
 * (X0, X1), halving weight memory traffic while preserving bit-for-bit identity
 * with 4 independent B=1 VNNI dot products (proved from decoded ELF bytes in
 * AsIf/X86/PackedGemmVNNI.lean and live-pinned via tools/check_text.py).
 */
    .text
    .globl as_if_vnni_gemm_2x2_loop
    .type as_if_vnni_gemm_2x2_loop, @function
    .p2align 4
as_if_vnni_gemm_2x2_loop:
    vpxord      %zmm0, %zmm0, %zmm0
    vpxord      %zmm1, %zmm1, %zmm1
    vpxord      %zmm2, %zmm2, %zmm2
    vpxord      %zmm3, %zmm3, %zmm3
    testq       %r9, %r9
    jz          .Lgemm2x2_done
.Lgemm2x2_loop:
    vmovups     (%rdi), %zmm4
    vmovups     (%rsi), %zmm5
    vpdpbusd    (%rdx), %zmm4, %zmm0
    vpdpbusd    (%rcx), %zmm4, %zmm1
    vpdpbusd    (%rdx), %zmm5, %zmm2
    vpdpbusd    (%rcx), %zmm5, %zmm3
    addq        $64, %rdi
    addq        $64, %rsi
    addq        $64, %rdx
    addq        $64, %rcx
    subq        $1, %r9
    jnz         .Lgemm2x2_loop
.Lgemm2x2_done:
    vmovups     %zmm0, 0(%r8)
    vmovups     %zmm1, 64(%r8)
    vmovups     %zmm2, 128(%r8)
    vmovups     %zmm3, 192(%r8)
    vzeroupper
    ret
    .size as_if_vnni_gemm_2x2_loop, .-as_if_vnni_gemm_2x2_loop
    .section .note.GNU-stack,"",@progbits
