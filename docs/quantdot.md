# `Q4_0 × Q8_0` integer block products

A `Q4_0 × Q8_0` projection multiplies blocks of 32 four-bit weights and
eight-bit activations. The integer sum in a block is exact in any order.
Rounding starts when block sums are scaled and added in binary32, so that
order has to be fixed.

The [column comparison](q4-columns.md) times complete forward passes
against a packed Q4×Q8 baseline. It does not isolate the leaves below.
The [Q8 and NVFP4 timing studies](../benchmarks/README.md) use other
kernels.

## What Lean proves about the arithmetic

Statements are in [`QuantDot.lean`](../AsIf/Optimizations/QuantDot.lean).

- `vnni_unsigned_bias_identity`: for integer lists of equal length, adding 8
  to every weight and subtracting eight times the activation sum gives the
  original dot product. This justifies `VPDPBUSD`, which takes unsigned
  weights.
- `int4_int8_block32_bound`: a 32-element block with weights in [-8, 8] and
  activations in [-128, 128] has a dot product in [-32768, 32768].
  Actual signed codes range from −8 to 7 and −128 to 127 respectively.
  Taking both minima in all 32 positions reaches 32,768. A signed
  16-bit accumulator would overflow.
- `intDot_append`: the dot product of concatenated lists is the sum of the
  parts when the first parts have equal length. It is a statement about
  splitting, not about every reordering.
- `nat_le_2_24_exact_binary32`: every natural number up to 2²⁴ has an exact
  binary32 encoding.
- `mxfp4_e8m0_mul_factor_exact`: a power-of-two block scale can move across
  one rounded product when the weight and product stay normal after scaling
  and the product is below the largest finite value. This is
  `fmul_scaleDown_distrib` from [online softmax](online-softmax.md).
- `q4_q8_gemm_batch_invariant`: a batched result defined by mapping a row
  function has the row function's value at each row.

## The two leaves

| Leaf | x86-64 AVX-512 VNNI | AArch64 `SDOT` | RISC-V RVV 1.0 |
|---|---|---|---|
| Dot product | [`as_if_vnni_dot64_loop`](../kernels/x86_64/quantdot_vnni.S) | [`as_if_arm64_sdot_block32`](../kernels/aarch64/quantdot_sdot.S) | [`as_if_rvv_quantdot_block32`](../kernels/riscv/quantdot_rvv.S) |
| Two rows by two tokens | [`as_if_vnni_gemm_2x2_loop`](../kernels/x86_64/packed_gemm_vnni.S) | [`as_if_arm64_sdot_gemm_2x2_block32`](../kernels/aarch64/packed_gemm_sdot.S) | [`as_if_rvv_gemm_2x2_block32`](../kernels/riscv/packed_gemm_rvv.S) |

- `vnni_dot64_loop_correct` and `vnni_gemm_2x2_loop_correct` cover the x86
  loops for any block count under buffer, no-wraparound and stack
  hypotheses. The Arm and RISC-V leaves process one 32-element block.
- `vnni_block32_eq_signed_intDot` removes the bias from eight of the sixteen
  x86 lanes and gives the signed block product.
- `vnni_gemm_2x2_batch_invariant` says each accumulator depends only on its
  own weight and activation bytes.
- `three_isa_quantdot_equiv` in
  [`QuantDotRVV.lean`](../AsIf/RISCV/QuantDotRVV.lean) and
  `three_isa_packed_gemm_2x2_equiv` in
  [`PackedGemmRVV.lean`](../AsIf/RISCV/PackedGemmRVV.lean) equate the three
  decoded blocks. The memories must hold the same 32 weights and
  activations, with x86 weights stored plus eight. The RVV side needs at
  least four binary32 lanes per register, so VLEN of 128 or more.

These are theorems about instruction models and byte lists. See
[multi-architecture coverage](multi-arch.md) for byte checks and execution.

## Checks on a full projection

The workload has 1,024 rows, 4,096 columns and batch sizes 1 and 16. Block
sums are scaled and added in binary32 in a fixed order.

| Backend | Evidence for hash `88f781674f057025` |
|---|---|
| Ryzen 9 9950X | [The CPU test](../tests/kernels/llm_quantdot.c) prints it for one-row, four-row and decoded-leaf paths, with 0 / 1,024 differences from the scalar reference. |
| RADV and llvmpipe | [The Vulkan driver](../tests/kernels/vulkan_llm_q4_q8.c) pins it. [All 16,384 words at batch 16](verification-tiers.md#incomplete-vulkan-model-batches) were compared with the scalar result. |
| Tesla T4 | [Recorded](../tests/colab/evidence/t4-pilot.txt) |
| TPU v5e | [Recorded](../tests/colab/evidence/v5e-pilot.txt) |
| Apple M5 Pro | [NEON](../tests/kernels/arm64_sdot.c) and [Metal](../tests/kernels/metal_llm.m) drivers check their results. No log is tracked. |

On the same CPU fixture a loop that dequantizes and accumulates in binary32
differs on 1,001 of 1,024 rows, by up to 3,234 ULP. That is a difference
between two summation orders. Neither is the exact real result.

The [JAX comparison](../tests/cross/q4_jax.py) tests separate and
fused binary32 updates on the same arrays. On the [pinned CPU
build](inference-audit.md#a-quantized-projection-can-acquire-a-floating-point-contraction)
both the plain expression and a binary64 product converted back to
binary32 differed from separate rounding in 794 of 1,024 rows.
A barrier restored the expected words for this fixture. The
[TPU run](accelerators.md#physical-v5e-pilot) matched separate rounding
even without a barrier. The JAX versions also differ.

Replay the CPU checks with `make llm-quantdot packed-gemm-vnni`, the byte
checks with `make quantdot-text packed-gemm-vnni-text` and the Vulkan checks
with `make gpu-quantdot-soft` or `make gpu-quantdot`.
