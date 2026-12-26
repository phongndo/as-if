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

In the [loop measurements](quotient-results.md#absorbing-a-rounded-subtraction)
the change was faster than vector division, but not in general faster than
the simpler rule that keeps the subtraction.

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
For `m = 3` the proof needs the [tie argument](nms.md#a-fused-test-at-one-half)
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
The original run left signed overflow unchecked. Nix's Clang passes `-fwrapv`,
which [hides it from UBSan](compiler-audit.md).
The sweep agreed on 25,769,803,776 probe pairs, of which 14,970,055,318
exceeded one half and 6,442,385,402 exceeded one. The binary contains
separate `vsubss`, `vdivss` and `vfmsub231ss` instructions for the
two methods.

## LLVM experiment

`opt -load-pass-plugin=build/AsIf.so -passes=as-if-divide-difference
-verify-each` selects only this rule. The [matcher](../llvm/Divide.h)
requires an ordinary single-use `fsub` whose second operand is the
dividend, a single-use `fdiv` and optionally a single-use `fpext` to
double. As in the other [quotient passes](divide.md#llvm-23-experiment),
normalize the predicate and constant first. This version takes binary32
and binary64 scalars or fixed-length vectors with splat thresholds.
Possibly undefined operands are frozen before sharing them between
the direction comparison and the FMA. This experiment keeps the
signed-zero distinction even in the exceptional cases.

A [separate proof for the scalar fixtures](refinement.md#a-witness-for-the-whole-answer)
allows the two source reads of `x` to differ. To justify one target
answer, choose the same legal word for both. Splitting `y` between the
FMA and the direction test can break the argument even for a fixed
numerator of +0.

`make difference-proof` [parses the transformed functions](../tests/llvm/difference.py)
and checks the exact coefficient, input order, sign changes, select,
comparison and optional complement against `verified` or `promoted`.
The 65 unchanged controls include constrained FP, strict functions,
denormal overrides, fast-math flags, `!fpmath`, other uses of the
intermediates, wrong operand sharing, out-of-range thresholds, poison
splats and scalable vectors. Lean rejects three mutations: using two in
place of three, reversing the direction and negating the wrong input.

| Fixture | Functions | Lanes | Distinct proofs | Native pair/shape checks | `.text` bytes, before → after |
|---|---:|---:|---:|---:|---:|
| Same precision | 96 | 512 | 32 | 3,145,728 | 3,569 → 5,110 |
| Float extended to double | 192 | 1,344 | 64 | 6,291,456 | 10,229 → 10,230 |

`make difference-native` separately compiles the generated functions
and their [callers](../tests/llvm/divide_native.py) with `llc -O3
-mtriple=x86_64-unknown-linux-gnu -mcpu=native -relocation-model=pic`.
Both arms matched the integer oracle on z, including all eight predicate
orientations per pair. The C caller also passed UBSan. The 288 static
subtractions and 288 divides became 288 fused instructions. No
conversion, standalone FP subtraction, division or call remained in
the optimized objects. Their SHA-256 digests, in table order, are
`cdaa26a87c2266224e2ee1be66bdb16d9a2a2d74579ae1375d634cb027f6574a`
and `e1752e82e928a2677216e6e3e75e77d1bd7be9ad57c5ec4e3779cfac4a5a1db6`.

The kernel checks reflected expressions on defined lanes. The fixture
generator, parser, treatment of `undef` and poison, correspondence to
LLVM semantics and emitted machine code require separate trust.
