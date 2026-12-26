# Distance comparisons and correctly rounded norms

A radius test `hypot(x, y) < r` can often be settled without computing the
norm. Producing the rounded norm itself is a separate problem, and
[widening to binary64 alone is not enough](hypot-audit.md). Timings are in
the [distance measurements](hypot-results.md).

## Specification

[`Hypot.lean`](../AsIf/Float/Hypot.lean) defines `hypot` and `hypot3` on
integer grids for any format, rounded to nearest even. Infinity wins over any
NaN, including a signaling one. Exception flags and the behavior of a system
library are outside the definition.

- `mag_correct` and `mag_optimal` say that the result is the nearest value,
  with ties to even.
- `tie_even_binary32`, `tie_odd_binary32` and their binary64 counterparts give
  exact halfway cases from scaled 3-4-5 triangles. A square root has none, so
  a norm needs an explicit tie rule.

[`EFT.lean`](../AsIf/Float/EFT.lean) supplies the rounding error bounds and
Sterbenz's lemma.

## Deciding a comparison

[`HypotCompare.lean`](../AsIf/Optimizations/HypotCompare.lean) works for any
format and any finite positive `r`.

- `hypot_lt_iff` and the forms for `≤`, `>`, `≥` and three dimensions reduce
  the comparison to bounds on each input and one exact test of the sum of
  squares against a squared midpoint.
- `fma2_uniform_guard` covers inputs with `|x| < r` and `|y| < r`. Let `cut` be
  the rounded squared midpoint, `t = FMA(x, x, -cut)` and
  `d = FMA(y, y, t)`. If `|d| > eps`, the sign of `d` decides the comparison.
  The constant `eps` must satisfy listed inequalities on the grid spacing.
- `fma3_residual_error` bounds the error of the three-dimensional form.

Lanes with `|d| ≤ eps` need another method.
[`HypotExact.lean`](../AsIf/Optimizations/HypotExact.lean) gives one for
binary32. `f32_widen_sterbenz_lt_exact` compares the smaller square with the
midpoint minus the larger square, using one rounded binary64 subtraction. It
assumes `|y| ≤ |x| < r` and that both squares and the squared midpoint are
exact in binary64.

`widen_cr_f32_core` concerns the value. If the binary64 root is inside the
stated range and at least three steps from every binary32 midpoint, narrowing
it gives the correctly rounded norm. Without that guard
[normal inputs give wrong results](hypot-audit.md).

## Machine code

`make hypot-text` compares the Lean byte strings with the object, the linked
test and its live mapping. The theorems use the project's
[x86 instruction model](x86-isa.md) and assume valid, disjoint memory, the
calling convention and valid stored constants.

| Kernel | Size | What is proved |
|---|---:|---|
| [`as_if_hypotf_lt_block16`](../AsIf/X86/HypotBlock.lean) | 121 B | Lanes with a clear ambiguity bit are right |
| [`as_if_hypot_lt_block8`](../AsIf/X86/HypotBlock.lean) | 126 B | The same for binary64 |
| [`as_if_hypotf_lt_row`](../AsIf/X86/HypotLoop.lean) | 456 B | Whole loop below 2⁴⁸ blocks. Each lane is right or its block is in the log |
| [`as_if_hypot_lt_row`](../AsIf/X86/HypotLoop64.lean) | 456 B | The same for binary64 |
| [`as_if_hypotf_lt_f64_block8`](../AsIf/X86/HypotF64Block.lean) | 130 B | All eight binary32 lanes are right |
| [`as_if_hypotf_cr_block8`](../AsIf/X86/HypotCRBlock.lean) | 154 B | Lanes with a clear slow bit hold the rounded norm |

The [C wrapper](../kernels/x86_64/hypot.h) computes the constants and settles
the ambiguous lanes. It is tested and has no proof. The same applies to the
array routine for binary64 values, the three-dimensional kernel and the
neighbor-graph drivers.

### One active RDNA 2 lane

[`amd_hypot_core_exact`](../AsIf/GPU/AMDHypot.lean) covers a separate
captured instruction sequence with the radius fixed at **one**. For
each pair of binary32 words the decoded body stores a tag. Tag 1
certifies that the rounded norm is below one, tag 0 certifies the
opposite decision and tag 2 requires a separate test. The proof assumes
the modeled FMA rounding and leaves addressing, descriptors, lane
activation and the fallback outside its scope. `make gpu-hypot-isa`
[checks the code](../tools/check_radv_hypot.py) produced by the installed
driver. The [full shader tests](multi-arch.md#norm-comparison-on-rdna-2)
include the fallback. Reusing the same guard at radius eight gives a
[wrong answer](hypot-audit.md#two-wrong-comparisons-in-vulkan-shaders).

## Compiler pass

[`as-if-hypot`](../llvm/Hypot.h) replaces the comparison in ordinary C. It
needs an [explicit math contract](compiler-audit.md#opt-in-boundary-for-numerical-calls),
because a system `hypotf` need not be correctly rounded.

- 2D binary32: a finite positive constant or a runtime threshold.
- 2D binary64: constants with exponents in [-450, 500]. Runtime thresholds
  outside that band take the slow path.
- 3D: constants only, with exponents in [-50, 60] for binary32 and [-450, 500]
  for binary64.

Binary32 loops use the binary64 subtraction above, which vectorizes. Scalar
code behind a branch, and binary64, use the FMA test with a cold fallback. The
retained library call is part of that fallback for binary64 and 3D.

`make hypot-ir` checks the rewritten IR and the refusals, `make hypot-native`
runs compiled cases, and `make hypot-preimages` compares them with an
[exact reference](compiler-audit.md#two--and-three-dimensional-norms). The pass
itself has no proof.
