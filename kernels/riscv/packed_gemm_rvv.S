/* Bit-exact RISC-V RVV 1.0 (RV64GCV) Vector-Length-Agnostic 2x2 Register-Tiled
 * Q4_0 x Q8_0 Quantized GEMM Microkernel (32-element block, all VLEN >= 128).
 *
 * void as_if_rvv_gemm_2x2_block32(const int8_t *w0, const int8_t *w1,
 *                                 const int8_t *x0, const int8_t *x1,
 *                                 int32_t out[4]);
 *   LP64D: a0 = w0, a1 = w1, a2 = x0, a3 = x1, a4 = out[4].
 *
 * Loads each weight row (w0, w1) and activation token (x0, x1) ONCE into RVV
 * register groups (2x weight reuse, 2x activation reuse) and stores the 4 exact
 * signed 32-bit inner products:
 *   out[0] = w0 . x0,  out[1] = w0 . x1,  out[2] = w1 . x0,  out[3] = w1 . x1.
 *
 * Formally decoded and proved in AsIf/RISCV/PackedGemmRVV.lean to match both
 * x86-64 AVX-512 VNNI (118 B) and ARM64 NEON SDOT (100 B) bit-for-bit!
 */
    .text
    .globl as_if_rvv_gemm_2x2_block32
    .type as_if_rvv_gemm_2x2_block32, @function
    .p2align 2
as_if_rvv_gemm_2x2_block32:
    addi        t0, zero, 32
    vsetvli     zero, t0, e8, m2, ta, ma
    vle8.v      v2, (a0)
    vle8.v      v4, (a1)
    vle8.v      v6, (a2)
    vle8.v      v8, (a3)
    vwmul.vv    v12, v2, v6
    vwmul.vv    v16, v2, v8
    vwmul.vv    v20, v4, v6
    vwmul.vv    v24, v4, v8
    vsetivli    zero, 1, e32, m1, ta, ma
    vmv.v.i     v1, 0
    addi        t1, a4, 4
    addi        t2, a4, 8
    addi        t3, a4, 12
    vsetvli     zero, t0, e16, m4, ta, ma
    vwredsum.vs v0, v12, v1
    vsetivli    zero, 1, e32, m1, ta, ma
    vse32.v     v0, (a4)
    vsetvli     zero, t0, e16, m4, ta, ma
    vwredsum.vs v0, v16, v1
    vsetivli    zero, 1, e32, m1, ta, ma
    vse32.v     v0, (t1)
    vsetvli     zero, t0, e16, m4, ta, ma
    vwredsum.vs v0, v20, v1
    vsetivli    zero, 1, e32, m1, ta, ma
    vse32.v     v0, (t2)
    vsetvli     zero, t0, e16, m4, ta, ma
    vwredsum.vs v0, v24, v1
    vsetivli    zero, 1, e32, m1, ta, ma
    vse32.v     v0, (t3)
    ret
    .size as_if_rvv_gemm_2x2_block32, .-as_if_rvv_gemm_2x2_block32
    .section .note.GNU-stack,"",@progbits
