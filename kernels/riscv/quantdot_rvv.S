/*
 * RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic 32-Element Q4_0 x Q8_0 Dot Kernel (`as-if`).
 *
 * Signature (RISC-V LP64D ABI):
 *   int32_t as_if_rvv_quantdot_block32(
 *       const int8_t *w,   // a0 (x10): 32 signed Q4 weights in [-8, 7]
 *       const int8_t *x    // a1 (x11): 32 signed Q8 activations in [-128, 127]
 *   );
 *
 * Valid on EVERY RVV 1.0 processor (VLEN >= 128 => e8, m2 has VLMAX >= 32):
 *   - vwmul.vv computes exact 16-bit products in [-1024, 1024] (zero int16 overflow)
 *   - vwredsum.vs computes exact 32-bit widening sum in [-32768, 32768] (zero int32 overflow)
 *
 * Exact ELF .text bytes decoded and proved in AsIf/RISCV/QuantDotRVV.lean,
 * bridged directly to x86-64 AVX-512 VNNI (AsIf.X86.QuantDot) and ARM64 NEON SDOT
 * (AsIf.AArch64.QuantDotSDOT) via the 3-ISA equivalence theorem `three_isa_quantdot_equiv`!
 */
    .text
    .globl as_if_rvv_quantdot_block32
    .type as_if_rvv_quantdot_block32, @function
    .p2align 2
as_if_rvv_quantdot_block32:
    addi        t0, zero, 32
    vsetvli     zero, t0, e8, m2, ta, ma
    vle8.v      v2, (a0)
    vle8.v      v4, (a1)
    vwmul.vv    v8, v2, v4
    vsetivli    zero, 1, e32, m1, ta, ma
    vmv.v.i     v0, 0
    vsetvli     zero, t0, e16, m4, ta, ma
    vwredsum.vs v0, v8, v0
    vsetivli    zero, 1, e32, m1, ta, ma
    vmv.x.s     a0, v0
    ret
    .size as_if_rvv_quantdot_block32, .-as_if_rvv_quantdot_block32
    .section .note.GNU-stack,"",@progbits
