# RMSNorm with a fixed order of operations

CLM-016 combines three different questions. Does an ordered stream
of blocks define the same row as a single scan? Does a particular
device evaluate that row? How long does the implementation take?
The evidence differs for each.

## Contract

Use binary32, nearest-even, gradual underflow, explicit fused operations
and no other contraction or reassociation. The [CPU row](../kernels/x86_64/llm_rmsnorm.h)
requires positive width d divisible by 32, valid arrays of d floats,
and output disjoint from both inputs. The C loops have no tail.
The width conversion below is exact through 2²⁴. The observable is the
array of output words. Ignore exception flags and errno. The arithmetic
model uses a supplied NaN or, for the new scalar proof, `7fc00000`.
There is no cross-device NaN payload claim.

1. Start 32 accumulators at +0. In lane k, update with
   `fma(x[i],x[i],acc[k])` in order `i=k,k+32,…`.
2. Add pairs at offsets 16, 8, 4, 2 and 1. Compute the mean plus
   epsilon with `fma(total,RN(1/d),epsilon)`.
3. Compute `s = RN(1/RN(sqrt(mean)))` and then
   `RN(RN(x[i]*s)*w[i])`.

The two roundings in step 3 matter. As a model-free example, set
d = 32, epsilon = `3727c5ac` (binary32 `1e-5`), every weight to one,
`x[0] = 3/128` and all other inputs to +0. The mean including epsilon
is `37e3e2d6`. The two operations give `433fdc57`, while rounding the
mathematical reciprocal square root once gives `433fdc58`. The first
output is `408fe541` versus `408fe542`. The
[integer oracle](../tests/cross/rms_rows.py) computes both. The
[LayerNorm C implementation](../kernels/x86_64/llm_layernorm.h) uses
a different reciprocal-square-root routine.

## Proofs and limits

* **Independently verified in the arithmetic model.**
  [`twoPass_correct`](../AsIf/Optimizations/RMSArithmetic.lean) takes
  any partition of a nonempty sequence of paired 32-element input
  and weight blocks, including empty chunks. The element count is at
  most 2²⁴. Carry the count and 32 lanes between chunks, reduce once,
  then use one shared scale on all chunks. The theorem equates the
  output list to the row specification with `RN(1/d)`. It derives
  the denominator from the count and uses the integer algorithms for
  [square root and reciprocal](inference-audit.md#restoring-square-root-proof).
  Independently reduced chunks do not satisfy this hypothesis.
* [The earlier row specification](../AsIf/Optimizations/RMSNorm.lean)
  takes `oneCode` and `invD` as parameters and zips blocks, truncating
  to the shorter length. `sumSq32_append` preserves a left fold.
  `rmsnorm_batch_invariant` and `rmsnorm_batch_append` are laws of
  list mapping. The addition and scaling counterexamples concern
  explicit operands. They establish neither minimality nor a failure
  in every implementation that changes its parallelism.
* [The x86 proofs](../AsIf/X86/RMSNorm.lean) decode two byte strings
  and prove loop behavior under address, access, stack and separation
  hypotheses. Their lane corollaries use instruction-specific NaN
  rules. `make rmsnorm-text` compares bytes in the object, executable
  and live process. The scalar reduction and scale computation are
  outside those two instruction sequences.
* [AArch64](../AsIf/AArch64/RMSNormNEON.lean) and
  [RISC-V](../AsIf/RISCV/RMSNormRVV.lean) cover different execution
  units. The RISC-V entry points here are single vector steps. The
  three-ISA equalities concern lanes with finite operands, including
  a finite first product for scaling. The RVV-to-NEON lane equality
  uses the same definition. [Active length and caller obligations](cross-audit.md)
  still matter. There is no physical RISC-V result.

## Device evidence

**Reproduced for a fixture, refuted as a general hardware guarantee.**
The original 4096-wide fixture has digest `46382772b7ce9e42` on the
reported Zen 5, M5 Pro, Metal, RADV and llvmpipe paths. The
[CPU test](../tests/kernels/llm_rmsnorm.c) calls the same single-row
routine on 64 copies of one input. The original GPU comparisons also
repeat rows. On z, sequential accumulation changed 4096 outputs
(maximum distance 17 steps), changing multiplication order changed
1485 (2 steps), and the reciprocal-square-root estimate with one
refinement changed 3397 (3 steps). The historical Metal comparison
changed 3325 outputs but varied both reduction and reciprocal.

The fixture passed on the original Vulkan shader despite [three
distinct rounding errors](inference-audit.md#three-independent-rmsnorm-failures-clm-016)
on other inputs. See the linked ablations, [physical model comparisons](inference-audit.md)
and [replay commands](running.md#sparse-rmsnorm) for the repairs.
The CPU and GPU experiments cannot establish that device code
implements the mathematical row for every input.

**Performance unresolved.** The original measurements are preserved
in this file at `75a79f76`. Under the [benchmark protocol](../benchmarks/README.md),
the reported 18.44× and 11.25× ratios use a serial one-accumulator
baseline that changes all the outputs on the test row. The inherited
harness uses a fixed execution order despite its alternating-block
comment, and separately takes medians with different repetition
counts. Metal device timestamps and Vulkan host wall times also have
different boundaries. None of these ratios estimates the advantage
over an optimized implementation of the same contract.
