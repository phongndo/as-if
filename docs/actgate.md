# Activation thresholds as comparisons of the input

A comparison such as `1 / (1 + expf(-x)) > 0.8f` needs only one bit of
output. If the rounded activation is monotone, the comparison is equivalent
to comparing `x` with a stored word. The experimental pass
[`as-if-actgate`](../llvm/ActGate.h) does this for sigmoid, tanh, erf and
some SiLU thresholds.

The rewrite is valid only when the library functions return correctly
rounded results. A general system library does not promise that, so the pass
acts only on calls that carry the project's
[math contract](compiler-audit.md) or under an explicit experimental flag.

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

There is no Lean proof that a real exponential, tanh or erf satisfies the
hypotheses, that SiLU is monotone above a positive threshold, or that the
stored cuts are right.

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

- `make actgate-ir` checks the emitted comparisons for scalar and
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

[`SoftmaxArgmax.lean`](../AsIf/Optimizations/SoftmaxArgmax.lean) contains a
counterexample and a sufficient condition.

- `exp_near_zero_rounds_to_one_counterexample`: `z0 = 3e7fffff` is below
  `z1 = 3e800000`. Their rounded difference is -2⁻²⁶, and every value in
  [1 - 2⁻²⁶, 1] rounds to 1. Since `exp(-2⁻²⁶)` lies in that interval, a
  correctly rounded exponential gives equal probabilities. A lowest-index
  argmax then changes from 1 to 0. `make actgate-native` observes this with
  the host `expf`.
- `fdiv_strict_of_gap`: if `2²² · (b - a) > b` and the rounded `b / d` is
  normal and finite, then the rounded `a / d` is strictly smaller, for any
  positive `d`. This covers the division step. The gap has to be established
  on the computed exponentials.
- `invSigmoid_antitone`: `1 / (1 + exp(z))` is antitone under the same
  hypotheses as `sigmoid_monoSpec`. The pass uses this for two-class gates.
