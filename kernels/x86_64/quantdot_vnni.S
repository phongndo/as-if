/* Zen 5 AVX-512 VNNI 64-byte unsigned-x-signed dot-product loop.
 * Decoded and proved end-to-end from raw ELF .text bytes in AsIf/X86/QuantDot.lean
 * and live-pinned in build/quantdot_vnni-x86_64.o & build/test-llm-quantdot.
 *
 * System V AMD64 ABI:
 *   %rdi = const uint8_t *wu     (64 * n unsigned bytes u = q_w + 8)
 *   %rsi = const int8_t  *qx     (64 * n signed bytes q_x)
 *   %rdx = int32_t       *out16  (16 x int32 output accumulators, 64 bytes)
 *   %rcx = size_t         n      (number of 64-byte VNNI chunks)
 *
 * Clobbers: %rdi, %rsi, %rcx, %zmm0, %zmm1, flags. Preserves all callee-saved GPRs.
 */
        .text
        .p2align 4
        .globl  as_if_vnni_dot64_loop
        .type   as_if_vnni_dot64_loop, @function
as_if_vnni_dot64_loop:
        vpxord    %zmm0, %zmm0, %zmm0
        testq     %rcx, %rcx
        je        .Lvnni_done
.Lvnni_loop:
        vmovups   (%rdi), %zmm1
        vpdpbusd  (%rsi), %zmm1, %zmm0
        addq      $64, %rdi
        addq      $64, %rsi
        subq      $1, %rcx
        jne       .Lvnni_loop
.Lvnni_done:
        vmovups   %zmm0, (%rdx)
        vzeroupper
        ret
        .globl  as_if_vnni_dot64_loop_end
as_if_vnni_dot64_loop_end:
        .size   as_if_vnni_dot64_loop, .-as_if_vnni_dot64_loop

        .section .note.GNU-stack,"",@progbits
