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
The related LLVM discussions include [#55918](https://github.com/llvm/llvm-project/issues/55918),
[#91707](https://github.com/llvm/llvm-project/pull/91707) and the
[zero-threshold case](https://github.com/llvm/llvm-project/pull/101626).
