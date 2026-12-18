# Comparing a rounded square root without computing it

Consider a filter `sqrt(x) < y`, where both operands have the same binary
format and the result of the square root is rounded to nearest, ties to
even. The comparison is the only observable. We want the same Boolean,
even one input unit from a decision boundary. This excludes programs
that inspect floating-point status, require traps or observe `errno`.
Inputs and outputs use gradual underflow.

An example in binary32: `x = 0x40100001`, `y = 0x3fc00001`. The rounded
square root equals `y`, so the test is false. The rounded square of `y`
is `0x40100002`; comparing `x` with that value would return true. Neither
input is near underflow or overflow.

## Rule

For finite `x ≥ 0` and finite `y > 0`, let `a` be the immediately
preceding floating-point value below `y`. Then

```
RN(√x) < y   ⇔   x ≤ a · y   ⇔   x ≤ RD(a · y).
```

`RN` is round-to-nearest, `RD` rounds toward negative infinity, and the
middle product is exact. For `≤ y`, use the product of `y` and its
successor. This includes `y = 0`. The largest finite threshold and
infinity require separate handling. For a constant threshold, even the
directed rounding takes place at compile time.

### Why the adjacent product works

Write `s = y − a`. The midpoint between the two possible results is
`a + s/2`. Its square is `a·y + s²/4`. An admissible input **strictly
above** `a·y` is at least `a·y + s²`. Thus no halfway case can occur.
The extra quarter step drops out of the comparison.

Here is the spacing argument in the proof. Measure numbers in units
of the smallest subnormal `u = 2⁻ᵠ`, and products in units of `u²`.
The scaled step `S = s/u` is a power of two. Both adjacent operands
are integer multiples of `S`. If `S = 1`, the claim follows immediately
from integrality. Otherwise `a/u ≥ n·S` where `n` is the number of
fraction patterns. The scaled product is at least `2n·S²` since `n ≥ 2`.
Writing `T` for the spacing at `x` in units of `u`, the scaled input
`x/u²` is below `2n·T·2^q`. Consequently `S² ≤ T·2^q` when `x > a·y`.
Both are powers of two, so `S²` divides `T·2^q`. Both the input and
product are multiples of `S²`, giving the gap.

## Evidence

* [Grid.root_correct and Grid.root_optimal](../AsIf/Float/Root.lean)
  give a terminating reference algorithm using squared arithmetic
  midpoints and prove strict nearestness against every competing point.
  `root_gap` proves the spacing result for a family of binary grids.
* [Grid.down_maximal](../AsIf/Float/Directed.lean) proves the directed
  result is the largest representable finite value below or equal to
  the exact product, including saturation and subnormal results.
* [RootCompare.correct](../AsIf/Optimizations/RootCompare.lean) covers
  all sign and magnitude patterns. It accounts for both zeros,
  ±∞, negative radicands and both NaN classes using the comparison
  projection in [Format](../AsIf/Float/Format.lean). `binary32` and
  `binary64` quantify over both words and the four predicate bits
  (equal, greater, less, unordered). A negative nonzero input or NaN
  yields unordered; a negative nonzero threshold is below every valid
  result. Payloads and zero signs are invisible to these comparisons.
  `certificate_iff` checks a supplied cut by testing adjacent values.

The definitions use exact integer arithmetic. The theorems do not by
themselves establish how a compiler matches IR or which bytes execute.

### Prior work

The adjacent-product criterion is the **Tuckerman rounding test**.
P. W. Markstein describes it in [*Computation of elementary functions on
the IBM RISC System/6000 processor*](https://doi.org/10.1147/rd.341.0111)
(1990), equation (10) and the subsequent discussion of `x − g² = ±g`.
It decides whether a candidate square root is rounded correctly. Here
we use each endpoint independently to eliminate an operation whose only
observable is a comparison. For the general no-midpoint result, see
[Jeannerod, Louvet, Muller and Panhaleux](https://doi.org/10.1109/TC.2010.144)
(2011), §2.1. [Kahan's 1996 test note](https://people.eecs.berkeley.edu/~wkahan/SQRTest.pdf)
explains why random testing alone misses near-midpoint cases.

[GCC `match.pd`](https://gnu.googlesource.com/gcc/+/5e9057c66637d0799fd249f0fce965febcac3128/gcc/match.pd#8991)
already handles several constant square-root comparisons under
`flag_unsafe_math_optimizations && !flag_errno_math`. Its general case
starts from a rounded square and checks square roots at that value and
possibly a neighbor. The LLVM experiment uses directed products and
requires no fast-math flags. No claim of priority for the arithmetic
criterion or the idea of optimizing these comparisons is intended.
The related LLVM discussions include [#55918](https://github.com/llvm/llvm-project/issues/55918),
[#91707](https://github.com/llvm/llvm-project/pull/91707) and the
[zero-threshold case](https://github.com/llvm/llvm-project/pull/101626).

## LLVM 23 pass and translation check

`make plugin root-ir root-proof` builds [the pass](../llvm/AsIf.cpp),
checks IR shapes, and checks specific lowered expressions as follows:

1. [Generate](../tests/llvm/roots.py) 1,152 scalar functions: 18 thresholds
   × 16 predicates × binary16, BF16, binary32 and binary64. Alternate the
   operand order. Run `opt -load-pass-plugin=build/AsIf.so -passes=as-if
   -verify-each`. The pass uses LLVM's APFloat for the adjacent product.
2. Parse the resulting comparisons and Boolean instructions into
   [Filter](../AsIf/Semantics/Filter.lean). Use LLVM bitcasts to read
   decimal constants back as raw words. Independently propose the cuts
   with integer binary search. See `build/roots{,.after}.ll` and
   `build/CheckRoots.lean`.
3. Check each expression by kernel reduction. [RootCompare.sound](../AsIf/Optimizations/RootCheck.lean)
   proves acceptance implies equality with the reference for **every
   input word**. Each cut needs only two neighboring values. Boolean
   equality needs just the unordered case, rank zero, and one representative
   after each distinct comparison edge. `Filter.agrees_iff` proves sufficiency.
   Ranks extend from −∞ to +∞ and identify ±0. A first checker attempted
   equality beyond +∞ too, rejecting correct infinity rewrites. The
   restriction to actual ranks is justified by `Format.rank_bound`.
4. Negative controls perturb a cut, remove the nonnegative-input guard
   and replace the strict bound by the rounded square. All three must
   be rejected. These examples check the checker, including its failure path.

The pass targets single-use `llvm.sqrt`, ordinary IEEE denormal modes,
and a scalar constant or vector splat. It rejects strict FP functions,
approximate operations and explicit accuracy metadata. An operand which
could be `undef` or poison is frozen before duplication. Tests cover
some refusal cases and splat lowering. The rank model concerns **defined
floating-point inputs**. The IR reader, the Python parser, handling
of `undef` and poison, optimization pipeline and machine code generation
are outside the proof. Kernel reduction covers the reflected scalar
expressions. There is no blanket proof of the C++ plugin.
