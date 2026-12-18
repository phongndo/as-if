# Fusing a subtraction and division in a comparison

For **any two words** `x,y` of the same binary format, including
infinities, NaNs and either zero sign, compare a rounded quotient:

```
q = RN(x / RN(y - x))
r = fma(m, x, -y)
q > c    ↔    (x > y ? -r : r) > 0
```

This works for `c = 0.5, m = 3` and `c = 1, m = 2`. The comparisons
are ordered and strict. The FMA has one nearest-even rounding.
There is no positivity or magnitude check. For `x = y ≠ 0` finite,
the subtraction produces **+0**. Positive inputs give +∞ and negative
inputs give −∞, so equality must take the unnegated branch. Just using
the sign of the residual fails even at `x = 1, y = 0`.

## Why this works

For finite inputs, the true region is exactly

```
(x > 0 and x ≤ y < m·x) or (x < 0 and m·x < y < x)
```

with exact products. First apply the [power-of-two quotient rule](divide.md)
to the rounded denominator. Only the same-sign, increasing-magnitude case can
survive, with equality excluded for negative `x`. The difference in
magnitudes cannot overflow there. For `m = 2` the difference crosses
the threshold at `|x|`: when `|y| < 2|x|`, the gap is a positive
multiple of the spacing at `|x|`, at least the gap to its predecessor.
For `m = 3` we need the more delicate [tie argument](nms.md#a-fused-test-at-one-half)
at `2|x|` when `|y| ≥ 2|x|`; below that, monotonicity suffices. The
exact FMA residual is an integer multiple of the subnormal unit and
its strict sign survives rounding. Nonfinite cases are checked
separately, including both signs of infinite denominators and invalid
subtractions.

[`Difference.correct`](../AsIf/Optimizations/DivideDifference.lean)
proves this rule, `lower` includes floating-point negation on words,
and `binary16`, `bfloat16`, `binary32`, `binary64` instantiate both
cutoffs. `verified` includes the predicate normalization, and `promoted`
also handles binary32 division before a binary64 comparison. For example,
the rule with `m = 2` applies to strict double thresholds in
`[1, 1+2⁻²³)`. For inclusive comparisons take the predecessor **in
the comparison precision** before testing either interval. The rule
does not replace `q ≥ 1` itself. As elsewhere, the observable is a
Boolean; exception flags, traps, the quotient and intermediate NaN
payloads are outside the contract.

## Where the rule stops

Four checked binary32 counterexamples in the same file delimit the rule.
`quarter` uses `x=3f800001, y=40a00001`: `fma(5,x,-y)` is positive
but `q` does not exceed 0.25. `three_quarters` gives `7x > 3y` yet
`q ≤ 0.75` with `x=3f400002, y=3fe00002`. `cancellation` checks the
equal-input and reversed-sign cases above. `plus` concerns a different
expression, `RN(x/RN(x+y))`: at `x=1` both neighbors of `y=1` give
exactly 0.5. Comparing `x` directly with `y` fails for strict and
inclusive tests on opposite sides.

## Replay

`make check replay` checks the Lean theorems, audits their dependencies
and replays the imported modules with a fresh kernel. On Linux x86-64,
`make difference-isa` also checks [scalar instructions](../tests/isa/difference.c)
against [Lean](../tests/isa/Difference.lean). The C test uses a separate
[integer subtraction](../tests/llvm/subtract.h) followed by [quotient
and remainder rounding](../tests/llvm/divide_oracle.h). Compare the
subtraction, quotient and both FMA results bitwise except for NaN
payloads and signs. Check both comparisons and the direction at equality.

`make difference-all` visits all binary32 `x` words. The six choices
of `y` are `x` itself, a permutation of all words, and the two adjacent
magnitudes bracketing each exact `2|x|` and `3|x|`, retaining the sign
of `x`. Use the last magnitude strictly below and the first at or
above each boundary. For zero use zero and the least subnormal; for a
nonfinite `x` use the largest finite magnitude and infinity. The
independent interval test uses binary64, which represents both integer
multiples of a finite binary32 exactly. This covers every numerator
and both sides of the decision boundaries. The all-pairs result is
the Lean theorem.

On the Ryzen 9 9950X with Clang 23.1.5 (`-O3 -fno-fast-math
-ffp-contract=off -fno-lto -fno-math-errno`), 8,192 observations per
width matched Lean, and 1,048,576 per width matched integer arithmetic.
An `-O2 -fsanitize=undefined -fno-sanitize-recover=all` build gave the
same observation stream (SHA-256
`0d4f6f92be7cf70f646eeb3b61a63610f411751ecf77239a236cf07bd5c8ed95`).
The sweep agreed on 25,769,803,776 probe pairs, of which 14,970,055,318
exceeded one half and 6,442,385,402 exceeded one. The binary contains
separate `vsubss`, `vdivss` and `vfmsub231ss` instructions for the
two methods.
