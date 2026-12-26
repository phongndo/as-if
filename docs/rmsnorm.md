# RMSNorm with a fixed order of operations

RMSNorm divides a vector by its root mean square. In binary32 the result
depends on the order of the additions and on where the reciprocal square root
is rounded. This page fixes one order and asks whether a row can be split into
blocks, and whether each implementation follows that order.

No archived timing exists for these implementations.

## Contract

Use binary32, nearest-even, gradual underflow, explicit fused operations
and no other contraction or reassociation. The [CPU row](../kernels/x86_64/llm_rmsnorm.h)
requires positive width d divisible by 32, valid arrays of d floats,
and output disjoint from both inputs. The C loops have no tail.
The width conversion below is exact through 2²⁴. Only the output words are
compared. Exception flags, errno and NaN payloads across devices are outside
the claim.

1. Start 32 accumulators at +0. In lane k, update with
   `fma(x[i],x[i],acc[k])` in order `i=k,k+32,…`.
2. Add pairs at offsets 16, 8, 4, 2 and 1. Compute the mean plus
   epsilon with `fma(total,RN(1/d),epsilon)`.
3. Compute `s = RN(1/RN(sqrt(mean)))` and then
   `RN(RN(x[i]*s)*w[i])`.

The two roundings in step 3 matter. For example, set d = 32, epsilon = `3727c5ac` (binary32 `1e-5`), every weight to one,
`x[0] = 3/128` and all other inputs to +0. The mean including epsilon
is `37e3e2d6`. The two operations give `433fdc57`, while rounding the
mathematical reciprocal square root once gives `433fdc58`. The first
output is `408fe541` versus `408fe542`. The
[integer oracle](../tests/cross/rms_rows.py) computes both. The
[LayerNorm C implementation](../kernels/x86_64/llm_layernorm.h) uses
a different reciprocal-square-root routine.

## Proofs and limits

* [`twoPass_correct`](../AsIf/Optimizations/RMSArithmetic.lean) takes
  any partition of a nonempty sequence of paired 32-element input
  and weight blocks, including empty chunks. The element count is at
  most 2²⁴. Carry the count and 32 lanes between chunks, reduce once,
  then use one shared scale on all chunks. The theorem equates the
  output list to the row specification with `RN(1/d)`. It derives
  the denominator from the count and uses the integer algorithms for
  [square root and reciprocal](inference-audit.md#restoring-square-root-proof).
  Independently reduced chunks do not satisfy this hypothesis.
* [The row specification](../AsIf/Optimizations/RMSNorm.lean) takes
  `oneCode` and `invD` as parameters and zips blocks, truncating to the
  shorter length. `sumSq32_append` splits a left fold.
  `rmsnorm_batch_invariant` and `rmsnorm_batch_append` are laws of list
  mapping, because the definition treats each row separately. They say
  nothing about an implementation that mixes rows.
  `sum_sq_nonassoc_counterexample` and `scale_assoc_counterexample` give
  operands for which another order changes the result.
* [The x86 proofs](../AsIf/X86/RMSNorm.lean) decode two byte strings
  and prove loop behavior under address, access, stack and separation
  hypotheses. Their lane corollaries use instruction-specific NaN
  rules. `make rmsnorm-text` compares bytes in the object, executable
  and live process. The scalar reduction and scale computation are
  outside those two instruction sequences.
* [AArch64](../AsIf/AArch64/RMSNormNEON.lean) and
  [RISC-V](../AsIf/RISCV/RMSNormRVV.lean) have their own decoded leaves.
  The RISC-V entry points are single vector steps, and the caller must
  [limit the requested length](cross-audit.md#which-lanes-exist). The
  three-ISA equalities assume finite operands, and a finite first product
  for scaling. The RVV-to-NEON equality holds by definition. Both leaves
  [run under QEMU](multi-arch.md#execution-under-qemu) against scalar C. No
  physical RISC-V result exists.

## Device evidence

The [CPU test](../tests/kernels/llm_rmsnorm.c) runs one 4,096-wide row on
Zen 5 and compares the fixed order with three alternatives:

| Change | Outputs that differ, of 4,096 | Largest distance |
|---|---:|---:|
| Sequential accumulation | 4,096 | 17 steps |
| Another multiplication order | 1,485 | 2 steps |
| Reciprocal-root estimate with one refinement | 3,397 | 3 steps |

One matching row is weak evidence. An earlier Vulkan shader reproduced this
row and still had
[three rounding errors](inference-audit.md#three-independent-rmsnorm-failures-clm-016)
on other inputs. At width 576, use only column zero, set the weights
to one and use epsilon `3727c5ac`. The three input values 11/128,
18/128 and 41/128 respectively expose square root, reciprocal and
mean contraction on RADV. The software renderer passed the defective
shader. See the [model comparisons](inference-audit.md) and
[replay commands](running.md#sparse-rmsnorm) for the repaired shaders. No
experiment here shows that device code follows the row for every input.
