# Pulling comparisons through rounded operations

Consider a comparison of an expression in one input with a constant.
The only observable is the Boolean. In the expression, a step may:

* add or subtract a finite constant of either sign;
* multiply or divide by a positive, finite constant;
* evaluate `fma(x, a, b)` with finite `a > 0` and finite `b`;
* take a square root.

All operands have one binary format. Each instruction rounds separately
to nearest, ties to even, with gradual underflow. FMA rounds only once.
Traps, FP status flags and errno are excluded. The input, intermediate
results and final comparison constant may be zeros of either sign,
finite values, infinities or NaNs. All 16 LLVM comparison predicate
masks are covered.

## Why three boundaries suffice

Number the **ordered** inputs from 1 (−∞) through `2·inf+1` (+∞), where
`inf` is the positive infinity encoding. Both zeros get key `inf+1`.
Give all NaNs key 0. A rounded positive-slope affine operation preserves
infinities and propagates NaNs. A square root maps all strictly negative
inputs to NaN. With this convention every step is nondecreasing in key.
The comparison still treats every NaN as unordered.

For a non-NaN comparison constant with key `y`, take the preimages of
the closed prefixes ending at **0**, **y−1** and **y**. Their last keys
partition the inputs into unordered, less, equal and greater. Some parts
can be empty. The first boundary is important even when the threshold is
positive: a square root can see a negative input rounded to −0 by an
earlier operation. For example, in binary32 with `u = 2⁻¹⁴⁹`,
`sqrt(x/320) ≤ 0` accepts the entire closed interval `[−160u, 160u]`.
At each endpoint the division tie rounds to zero. The next more negative
input produces a NaN at the square root. A guard on `x ≥ 0` would lose
160 inputs.

## Evidence

1. [Ordered](../AsIf/Float/Ordered.lean) relates the key representation
   to the signed exact arithmetic model. `rounded_mono` proves monotonicity
   using the [nearest-even rational proof](../AsIf/Float/Round.lean).
   `roundedLe_iff` reduces a test against a key to one midpoint comparison.
   Negative edges use the reflected magnitude pair with its own tie parity.
2. [Chain](../AsIf/Optimizations/Chain.lean) proves monotonicity of both
   kinds of steps. It checks an edge by testing the last accepted input
   and, unless at +∞, the next input. The square-root test uses the
   [adjacent-product theorem](root.md). `edge_iff` proves necessity and
   sufficiency; `path_sound` composes the checks. `propose_ok` proves that
   a terminating binary search always supplies a valid path.
3. [ChainOps](../AsIf/Optimizations/ChainOps.lean) gives a separate
   execution on interchange words. Finite values are signed integers in
   units of the smallest subnormal. Division uses the exact divisor, and
   the FMA definition is the same one used for dynamic root comparisons.
   `run_correct` proves the key calculation agrees after every chain,
   for every input word and every sequence of NaN results.
4. [Chain.sound](../AsIf/Optimizations/ChainCheck.lean) concludes that
   any accepted comparison expression gives the same predicate result
   as the original word computation. A [finite interval check](../AsIf/Semantics/Filter.lean)
   permits different Boolean implementations of the same filter.

`make check replay` imports the proofs, checks the dependency whitelist
and replays `AsIf` in a fresh Lean kernel. The proof ends at the reflected
expression. Translation to and from compiler IR, the optimization pipeline,
machine instructions and the runtime FP environment need separate checks.
