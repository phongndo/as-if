# Normal CDF rounding from rational approximations

The witnesses in [NormCdfCompare](../AsIf/Optimizations/NormCdfCompare.lean)
resolve two [binary64 disagreements](math-audit.md#which-compositions-actually-double-round)
independently of the candidate kernels and of Arb. Each row starts
with an exact binary32 input to the normal CDF Φ. Both formats use
round-to-nearest, ties to even.

| Input | Direct binary32 | Φ rounded once to binary64 | Narrowed to binary32 |
|---|---|---|---|
| `33a06c99` | `3f000001` | `3fe0000010000000` | `3f000000` |
| `b3206c99` | `3effffff` | `3fdffffff0000000` | `3f000000` |

Each intermediate word is a binary32 midpoint. The spacing below one
half is half the spacing above it. In both cases the even neighbor is
one half. A check against the narrowed result would reject a correctly
rounded implementation.

The theorem compares the direct and two-stage routes. The
[MPFR diagnostic](../tests/oracle/orders.c) instead rounds *each*
operation in `z = x / sqrt(2)` and the graphs `erfc(-z)/2` and
`(1+erf(z))/2` to 53 bits. It prints those CDF results without
asserting either value. Inspect the output of `make oracle-orders`
in the oracle shell before drawing conclusions about those graphs.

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
identities. The rational specification starts at these expansions.
The [scalar program proofs](#the-scalar-programs) use a separate
definition of Φ by an integral.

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

## Scaled complementary error function

The expression for erfcx at positive x ≥ 2 uses the
[Laplace continued fraction](https://dlmf.nist.gov/7.9.E1).
Normalize the successive denominators to one, obtaining

\[
 T_i = \frac{1}{1+ (i+1)T_{i+1}/(2x^2)}, \qquad
 \operatorname{erfcx}(x) = \frac{T_0}{x\sqrt{\pi}}.
\]

[NormalTail](../AsIf/Optimizations/NormalTail.lean) starts with a
terminal zero. Every possible longer suffix is in [0,1]. The rational
map reverses order, so applying it to both ends in reverse order at
each step yields an enclosure for *all* longer convergents. This avoids
forming either the tiny erfc or the large exponential. Elsewhere use
exp(x²) times erfc(x), with erf from the positive series. The relation
between the two analytic representations is taken from the cited
identity. The rational certificate assumes this analytic interpretation.

At `4a4ecf8b` the exact scaled function rounds to `3432c90d` in
binary32. The binary64 result `3e865921b0000000` narrows to
`3432c90e`. The certificate for x = −10 checks the overflow
midpoint directly. Thus even a finite argument can give +∞.
In the same [module](../AsIf/Optimizations/NormCdfCompare.lean)
`erfcx_antitone_cut_lt_iff` requires an antitone map, a value strictly
below the target at the cut and a proof that all earlier values are at
least the target. It cannot locate the first overflow from one example.

[The generated tables](../AsIf/Optimizations/GaussianTables.lean)
use the same enclosure checks for the stored corrections to atan,
atanpi, atan(x)/x, erf, erfc, erfcx, Φ, GELU, the normal density,
the Cauchy CDF and the log Cauchy density. The sign-reflected atan,
atanpi and erf cases are checked explicitly. In particular the two
[missed atan results](math-audit.md#an-arctangent-counterexample)
are now certified independently of the historical library comparison.
Each table theorem assumes membership of the input and output pair.
It does not establish that a running kernel looks up that pair.
The replay and scope are the same as for
[the natural function tables](math-audit.md#checking-the-natural-function-dictionaries).

## Logarithms of small probabilities

[ShiftedLog](../AsIf/Optimizations/ShiftedLog.lean) compares the positive
magnitude A + ln(z), z > 1, with a rounding midpoint M. The exponent
max(M−A, 0) is formed as a rational with exact integer subtraction.
For an upper comparison the checker can decrease this exponent to
384. The proof transfers the resulting strict inequality to the true
midpoint by monotonicity. This permits a finite computation even when
the width of one ulp of A would itself overflow an exponential.

For log Φ at x ≤ −4 the specification takes A = x²/2 and
z = |x|√(2π)/T₀ with successive continued-fraction parameters n/x².
For log erfc at x ≥ 3 it uses A = x² and z = x√π/T₀ with parameters
n/(2x²). These cutoffs select an expansion in the specification.
The fused implementation below starts at much larger magnitudes.
The [table obligations](../AsIf/Optimizations/TailTables.lean)
include both log functions. The separate theorem
`ShiftedLog.missed_tails` derives `cb000800 → d6001001` and
`df800000 → ff000000` in log Φ and `4b000800 → d6801001` in log erfc.
The second log Φ output is finite even though the square alone overflows.
All three inputs exposed errors in the [old tail rules](math-tails.md).

## Uniform large-tail proof

For a ≥ 2²³ there is a cheaper way to obtain the same specification.
[The two branch theorems](../AsIf/Optimizations/TailFMA.lean) start
from finite binary32 magnitude words. [TailInput](../AsIf/Optimizations/TailInput.lean)
decodes a as an integer, derives the [four divisibility windows](math-tails.md#one-fma-for-two-gaussian-log-tails)
and proves exact halving by the modeled multiplication, including
in the highest binade.

[TailCorrection](../AsIf/Optimizations/TailCorrection.lean) uses a
32-term enclosure and directed square roots to bound both normalizers
between 3/2 and 8/3. One step of the continued fraction bounds T₀
between 3/4 and 1 whenever its first numerator is at most 1/3.
Thus the logarithm argument lies between 3·2²³/2 and 32u/9, with
u the upper endpoint of a window. Directed exponential comparisons
at these endpoints imply the strict bounds on twice the log correction
throughout the window. All bounds hold for every sufficiently late
rational approximant.

[LogTail](../AsIf/Optimizations/LogTail.lean) excludes every possible
rounding cut between the bounds by square residues. [TailRounding](../AsIf/Optimizations/TailRounding.lean)
transfers this exclusion to the two sides of the rounding cell,
handling a lower cut below the square term by truncating its
displacement to zero. This gives a single proof for each branch with
no list of exceptional words. It proves the modeled arithmetic's
output words against the rational specification. Interpreting those
expansions as the classical functions uses the identities above.

## The scalar programs

The separate [real CDF proof](../real/AsIfReal/Normcdf.lean) defines
Φ by the Gaussian integral and proves `normcdf_erfc`. Its
`normcdff_correct` covers the generated scalar definition for every
finite binary32 input. The [erfcx](../real/AsIfReal/Erfcx.lean),
[log Φ](../real/AsIfReal/Logndtr.lean) and
[log erfc](../real/AsIfReal/Logerfc.lean) proofs likewise cover finite
inputs. [`Spec32`](../real/AsIfReal/Machine/Spec32.lean) collects the
cases, including exceptional inputs and zeros. The
[real proof target](math-core-lean.md#check-it) is `make proof-real`.
It trusts the C translation. These theorems give no binary64 accuracy
guarantee for a platform library, nor do they verify a compiler lowering
or floating-point status flags.
