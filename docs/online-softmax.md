# Online softmax with power-of-two rescaling

Streaming softmax keeps a running peak and rescales its accumulators when
the peak rises. The usual factor is a rounded `exp(old - new)`. Here the peak
is an integer exponent in base two and the factor is a power of two.

Power-of-two rescaling removes one source of rounding, under range
conditions stated below. It does not make online attention equal to global
attention. [The boundary study](attention-boundary.md) gives a normal-range
counterexample with an exponent gap of one.

No archived timing exists for these kernels.

## What Lean proves

All statements are in
[`OnlineSoftmax.lean`](../AsIf/Optimizations/OnlineSoftmax.lean). The
arithmetic results hold for a format with an even number of significand
steps per binade, which includes binary16, bfloat16, binary32 and binary64,
and for all four rounding modes.

- `standard_flash_rescale_not_distributive` is one binary32 witness. With
  `α = 3f400000`, `a = 3f800000` and `b = 3f800001`, `α · (a + b)` rounds to
  `3fc00000` and `(α · a) + (α · b)` to `3fc00001`. It does not show that
  this `α` is a value `exp` returns.
- `scalef_neg_int_eq_scaleDown` says scaling by `2^-s` only lowers the
  exponent when the input is finite and the result is normal.
- `fadd_scaleDown_distrib`, `fmul_scaleDown_distrib` and
  `fma_scaleDown_distrib` move an exact downscale through one rounded
  operation. Addition needs both inputs and the sum to stay normal after
  the shift, and a sum below the largest finite value. The product and FMA
  forms have matching conditions. Without them the identity can fail.
- `online_pow2_eq_twopass` compares two folds over the same list of
  already rounded tile sums. One rescales as the peak rises, the other
  scales every tile to the final peak. The hypothesis `NormalSafe` requires
  every tile and every prefix to stay normal at the final scale.
  Each stored magnitude must be strictly below the largest finite
  word, and the final online result must be a valid encoding.
  A zero tile fails the premise even if the final result is normal.
  The [gap-one example](attention-boundary.md#exponent-gap-one)
  meets the range checks but changes how the leaf products round.
  The theorem fixes those already formed summaries.
- `batch_eval_invariant` says that mapping a fixed function over a list
  gives entry `i` a result that depends only on entry `i`. A kernel has to
  be shown to compute each row that way.

## The rescaling leaf

One step computes `acc = acc * 2^-s + tile` per lane.

| ISA | Symbol | Instructions |
|---|---|---|
| x86-64 AVX-512F | [`as_if_online_rescale_add16`](../kernels/x86_64/online_rescale.S) | `VSCALEFPS`, `VADDPS` |
| AArch64 NEON | [`as_if_online_rescale_neon_loop`](../kernels/aarch64/online_rescale_neon.S) | `FMUL`, `FADD` |
| RISC-V RVV 1.0 | [`as_if_online_rescale_rvv_step`](../kernels/riscv/online_rescale_rvv.S) | `VFMUL`, `VFADD` |

Each leaf has a theorem about its decoded bytes.
`three_isa_online_rescale_equiv` in
[`OnlineRescaleRVV.lean`](../AsIf/RISCV/OnlineRescaleRVV.lean) equates the
three lane formulas for `s ≤ 126`, a finite accumulator that stays normal
after the shift, and a finite tile. The NEON and RVV formulas are the same
definition. [Multi-architecture coverage](multi-arch.md) covers byte checks,
execution and rounding-mode assumptions.

The outer loops, the `exp2` polynomial and the shaders are tested, not
proved.

## Checks

The fixed computation uses chunks of 16 lanes, a fixed summation tree and a
degree-seven polynomial. [The test](../tests/kernels/llm_softmax.c) measures
a polynomial error of at most 0.8706 ULP on a million-point grid over
[-0.5, 0.5]. That is a sampled figure, not a bound.

With 2,048 keys and scores in [-8, 8], tile sizes 16, 64 and 256 give the
two-pass result for both workloads. All three sizes are multiples of 16 and
visit the same chunks in the same order, so this does not test arbitrary
regrouping.

| Workload | Hash | Printed or enforced by |
|---|---|---|
| Softmax, 2,048 scores | `5c53b4e5dc8cbbfc` | CPU test, [Vulkan](../tests/kernels/vulkan_llm_softmax.c) and [Metal](../tests/kernels/metal_llm.m) drivers, [T4 record](../tests/colab/evidence/t4-pilot.txt) |
| Attention, 128 channels | `b3fbe944e7cd576d` | CPU test, [Metal driver](../tests/kernels/metal_llm.m) |

The Metal driver checks these hashes when it runs. No Metal log is tracked.
Metal fused `w0 * v0 + w8 * v8` even in safe math mode until
[the shader](../kernels/metal/asif_llm.metal) set
`#pragma clang fp contract(off)`.

The same CPU test measures rescaling by a rounded `exp`. On the Ryzen 9
9950X with that fixture:

| Tile sizes compared | Softmax words that differ | Attention words that differ |
|---|---:|---:|
| 16 and 64 | 2,048 / 2,048, at most 4 ULP | 120 / 128, at most 132 ULP |
| 16 and 256 | 2,048 / 2,048, at most 4 ULP | 122 / 128, at most 172 ULP |

These count changes with tile size. They do not say which result is closer
to exact softmax.

Replay with `make llm-softmax online-rescale-text`. The Vulkan tests are
`make gpu-llm-soft` and, on the AMD host, `make gpu-llm`.
