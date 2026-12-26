# Activation thresholds as comparisons of the input

A comparison such as `1 / (1 + expf(-x)) > 0.8f` needs only one bit of
output. If the rounded activation is monotone, the comparison is equivalent
to comparing `x` with a stored word. The experimental pass
[`as-if-actgate`](../llvm/ActGate.h) does this for sigmoid, tanh, erf and
some SiLU thresholds.

The computed cuts assume correctly rounded library results. Agreement
on the predicate at every input would suffice, even if some intermediate
words differed. A system library need not promise either. The pass
requires the project's [math contract](compiler-audit.md) or an explicit
experimental flag.

Changing the predicate changes the minimum amount of information.
For the [equality test](#exactly-two-comparisons), Lean proves the exact
binary32 interval and a matching lower bound on comparisons with constants.

No archived timing exists for this pass. The
[benchmark program](../benchmarks/actgate_bench.c) is kept, but its output
was not recorded.

## What Lean proves

[`ActivationGate.lean`](../AsIf/Optimizations/ActivationGate.lean) treats the
exponential as a supplied function on encodings. The results assume that it
is monotone, nonnegative and maps NaN to NaN. They hold for any format in
the project's IEEE model.

- `sigmoid_monoSpec`: the staged expression, with a rounded addition and a
  rounded division around that exponential, is then monotone on
  [-∞, +∞] and maps NaN to NaN.
- `sigmoid_ordGt_single_fcmp`: `sigmoid(x) > p` is one ordered comparison of
  `x` when `p` is not NaN and the cut lies in range. The general statements
  for the other predicates are in [MonotoneCompare](explog.md#what-lean-proves).
- `silu_neg_inf_is_nan`: if `exp(+∞)` is `+∞`, the staged SiLU returns NaN at
  `-∞`. A less-than test against a positive threshold is therefore not a
  single comparison of `x`, and the pass declines it.

The pass has no checked link to the particular library calls at its use
sites. SiLU monotonicity above a positive threshold and the general cut
search remain open obligations.

## Exactly two comparisons

Observe only whether the staged binary32 sigmoid is equal to 0.5.
Use a sign flip and round the exponential, sum and quotient separately
to nearest with ties to even. For the generated exponential,
[`staged_eq_half`](../real/AsIfReal/GateInterval.lean) proves the answer
on every input word, including both zeros, infinities and all NaNs.
In the [IR fixture](../tests/llvm/actgate.ll) the pass emits the following
two **ordered** tests on the same frozen input.

```llvm
%v = freeze float %x
%lo = fcmp ogt float %v, f0xB43FFFFF
%hi = fcmp ole float %v, f0x33C00000
%answer = and i1 %lo, %hi
```

Why these constants? The [interval proof](../AsIf/Optimizations/GateInterval.lean)
uses monotonicity and two adjacent pairs. The [real proof](../real/AsIfReal/GateInterval.lean)
supplies the hypotheses, including the exponential results below, for
`as_if_expf_cr`. Each column shows binary32 encodings. The
[independent calculation](../tests/llvm/actgate_interval.py) bounds the
Taylor remainder with rationals and checks both ends round to one word.

| Input x | exp(−x) | 1 + exp(−x) | Reciprocal | Equal to 0.5 |
| --- | --- | --- | --- | --- |
| `b43fffff` | `3f800002` | `40000001` | `3efffffe` | No |
| `b43ffffe` | `3f800001` | `40000000` | `3f000000` | Yes |
| `33c00000` | `3f7fffff` | `40000000` | `3f000000` | Yes |
| `33c00001` | `3f7ffffe` | `3fffffff` | `3f000001` | No |

**Necessity.** Even the four outcomes less, equal, greater and unordered
against one constant are [insufficient](../real/AsIfReal/GateInterval.lean).
For a nonpositive constant, the least positive subnormal and 1 compare
alike but need opposite answers. For a positive constant use 0 and −1.
A NaN constant tells the caller nothing. This excludes any decoder of
one such comparison. It gives no lower bound for integer bit operations
or for comparisons of a transformed argument.

**Sharing.** If only the two exterior words in the table are possible,
every source choice returns false. Using the right word for the first
comparison and the left for the second returns true. This is
[`independent_tests_fail`](../AsIf/Optimizations/GateInterval.lean), a
[refinement failure](choice-sharing.md) in a model of choices.
The IR check follows both uses back to one `freeze` and rejects changes
to that wiring. The proof does not model LLVM execution, floating-point
exceptions or the actual target library.

## How the pass finds a cut

It searches the ordered encodings with double-double arithmetic and declines
when a boundary point is within 2⁻⁷⁵ relative distance of a rounding
midpoint. The error bounds of that arithmetic are argued in the source, not
proved.

`1.0f / (1.0f + expf(-x))` rounds three times. Its result can differ from the
correctly rounded sigmoid, so the search for sigmoid evaluates the staged
form: a rounded exponential, then rounded addition and division. Large
arguments of tanh and erf are evaluated from their distance to 1.

## Checks

- `make actgate-ir` includes the [boundary and sharing check](../tests/llvm/actgate_interval.py)
  and checks the emitted comparisons for scalar and
  fixed-width vector fixtures. It also checks that the pass leaves fast-math,
  `nobuiltin`, strict FP, flushed subnormals, scalable vectors, multiple uses
  and variable thresholds alone.
- `make actgate-native` checks 30 compiled functions on 49,630,148
  comparisons with no mismatch. It samples one binary32 word in 2,048 plus
  neighborhoods of the boundaries. [The test](../tests/llvm/actgate_native.c)
  computes the elementary functions with MPFR.
- `make multiarch-codegen` compiles the rewritten comparisons for four other
  targets and inspects the text.

## Softmax does not preserve argmax in binary32

For the [exact first-index guard](softmax-index.md), the observation includes
the effect of the last rounded division. The results below explain why
the activation rewrite alone cannot justify removing softmax.

[`SoftmaxArgmax.lean`](../AsIf/Optimizations/SoftmaxArgmax.lean) contains a
counterexample and a sufficient condition.

- `exp_near_zero_rounds_to_one_counterexample`: `z0 = 3e7fffff` is below
  `z1 = 3e800000`. Their rounded difference is -2⁻²⁶, and every value in
  [1 - 2⁻²⁶, 1] rounds to 1. Since `exp(-2⁻²⁶)` lies in that interval, a
  correctly rounded exponential gives equal probabilities. A lowest-index
  argmax then changes from 1 to 0. The interval argument in that theorem
  does not evaluate an exponential. [A second proof](../AsIf/Optimizations/SoftmaxObservation.lean)
  evaluates the [generated exponential](../AsIf/MathCore/Source.lean) and
  the entire two-class expression on this pair. Compare its
  [real-function specification](../real/AsIfReal/Exp.lean).
  `make actgate-native` separately checks the example with the host `expf`.
- `fdiv_strict_of_gap`: if `2²² · (b - a) > b` and the rounded `b / d` is
  normal and finite, then the rounded `a / d` is strictly smaller, for any
  positive `d`. This covers the division step. The gap has to be established
  on the computed exponentials.
- `invSigmoid_antitone`: `1 / (1 + exp(z))` is antitone under the same
  hypotheses as `sigmoid_monoSpec`. The pass uses this for two-class gates.
