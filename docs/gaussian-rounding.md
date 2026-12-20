# Normal CDF rounding from rational approximations

The witnesses in [NormCdfCompare](../AsIf/Optimizations/NormCdfCompare.lean)
resolve two [binary64 disagreements](math-audit.md) independently of
the candidate kernels and of Arb. The positive input `33a06c99` rounds
directly to `3f000001`. The negative input `b3206c99` rounds directly
to `3effffff`. Both round through binary64 to `3f000000`. In each case
the intermediate value is a different binary32 midpoint. The spacing
below one half is half the spacing above it.

## Mathematical specification

The [Gaussian module](../AsIf/Optimizations/Gaussian.lean) uses the
[positive error-function expansion](https://dlmf.nist.gov/7.6.E2).
For nonnegative a, define the displacement of Φ(a) from 1/2 by

\[
  D(a) = \frac{a}{\exp(a^2/2)\sqrt{2\pi}}
   \sum_{n\ge 0}\frac{a^{2n}}{1\cdot3\cdots(2n+1)}.
\]

Add or subtract D according to the input sign. Define π as four
times arctan(1), using
[Euler's arctangent series, equation 28](https://cs.uwaterloo.ca/journals/JIS/VOL25/Abrarov/abrarov5.pdf#page=12).
For z between zero and one its initial term is z/(1+z²) and its
successive ratios are (2n+2)z²/((2n+3)(1+z²)). These are classical
identities. The formal specification starts at these expansions.
It does not derive them from an integral definition of Φ or a
geometric definition of π.

## Why finite checks suffice

[PositiveSeries](../AsIf/Optimizations/PositiveSeries.lean) expresses
a truncated series after normalizing its first term to one. Each
backward step maps a suffix t to 1 + rᵢt. Every term ratio must be
nonnegative and, from the chosen cutoff onward, at most 1/2. Beyond
that cutoff, any finite suffix lies between 0 and 2. The proof starts
with this entire interval and works backwards using directed integer
division. The early ratios can exceed one. Both the ratio bound and
the enclosure of **every longer partial sum** are checked.

[RootWindow](../AsIf/Optimizations/RootWindow.lean) computes a square
root rounded down to a dyadic grid by the integer square root. The
next grid point is an upper bound. For a finer grid, the lower
endpoint remains representable and still bounds the result from below.
The [expression checker](../AsIf/Optimizations/ExpExpr.lean) combines
these bounds with the [exponential enclosures](math-audit.md#five-missed-natural-logarithm-boundaries).
Strict separation by a common rational gap establishes the side of
each midpoint even in the limit. The relation excludes ties.

The statements apply to these input words, nearest rounding and
observable result bits. They do not include status flags, NaN payloads,
or implementation or compiler equivalence. The separate finite example
Φ(5.5) rounding to one disproves the proposed infinity test. It alone
does not establish an entire saturation interval. Use `make proof`
for elaboration and axiom checks and `make replay` for kernel replay.
