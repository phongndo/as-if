# Rounding the tails of seven special functions

[Independent audit](math-audit.md) · [Run guide](running.md#independent-math-reference)

A small relative error can reverse a rounding decision. Three different
mechanisms occur in the inherited code. An analytic term can break an
exact tie, cross a nearby midpoint, or keep a result finite. This study
uses nearest-even with gradual underflow, finite binary32 arguments in
the listed ranges, and observes every output bit. It excludes flags.

## Baseline census

The [integer checker](../tests/oracle/tails.c) links a separately compiled
scalar candidate. It enumerates every encoding in each stated range,
including both signs where indicated. These are [actual baseline results](../tests/oracle/evidence/tails-7804b6f1.txt)
on z with the original header from `75a79f76`, Clang 23.1.5,
`-O2 -mfma -fno-fast-math -ffp-contract=off -fno-lto`. The reference
derivations below are mathematical arguments, with a Lean result for
one rounding step. Enumeration checks the compiled implementation.
None of these counts includes the interior of a function's domain.

| Function | Finite range | Checked | Wrong |
|---|---|---:|---:|
| J₁ | −2⁻¹²⁵ < x < 2⁻¹²⁵ | 33,554,432 | 8,388,608 |
| Trigamma | x ≥ 2³³ | 796,917,760 | 8,176 |
| Dawson | abs(x) ≥ 2¹⁴ | 1,912,602,624 | 260,144 |
| Scaled E₁ | x ≥ 2²⁵ | 864,026,624 | 4,202,203 |
| exprel | x ≤ −30 | 1,032,847,360 | 6 |
| log Φ | x ≤ −2²³ | 880,803,840 | 3,509,460 |
| log erfc | x ≥ 2²³ | 880,803,840 | 34,773 |

### J₁ near zero

Write a = abs(x) = m·2⁻¹⁴⁹. Here m is the raw magnitude word, including
the first normal binade. The [Bessel series](https://dlmf.nist.gov/10.2.E2)
alternates with decreasing terms. For 0 < a < 2⁻¹²⁵,

    a/2 − a³/16 < J₁(a) < a/2.

The omitted term is smaller than half a subnormal unit. Even m therefore
rounds to m/2. Odd m falls strictly below the midpoint, giving floor(m/2)
irrespective of parity. Restore the sign by oddness, including signed zero.
The inherited rounding of a/2 alone fails exactly when m mod 4 = 3.
In particular a reference rounded first to binary64 makes the same mistake.

## A shared test for four reciprocal approximations

For a = m·2^(e−23), 2²³ ≤ m < 2²⁴, take h=1 for Dawson and h=0 otherwise.
In units U = 2^max(−149,−e−24−h), the leading term 2^−h/a equals T/(2m),
where T = 2^min(48,173−e−h). Let r be its rounded significand in these
units. No odd multiple of m equals T in these ranges. Relative distances
to the two midpoints are

    D−/T = (T − (2r−1)m)/T
    D+/T = ((2r+1)m − T)/T.

At an exact power of two the upper spacing can double. Using the smaller
upper distance is conservative there and no correction reaches it.
All corrections below move the result less than one U, so only one cut
can matter. The reference obtains r by integer division, reduces T for
subnormal outputs, and checks both bounds at each potential crossing.
A gap between the bounds containing a cut would be unresolved. There were
none. The test uses at most 128-bit integers. For the nested products the
largest exponents evaluated explicitly are 47 for trigamma and 23 for
Dawson. The remaining relative corrections are below 2⁻⁴⁸ ≤ 1/T.

* **Scaled E₁.** From the [integral](https://dlmf.nist.gov/6.2.E1), write
  G = exp(a) E₁(a) = E[1/(a+t)] with t exponentially distributed at rate
  one. Strict convexity gives G > 1/(a+1). Applying the same argument
  under the density t exp(−t) with mean 2 gives
  1/(a+2) < 1−aG < 1/(a+1). Thus D−·(a+2) ≤ T forces a decrement and
  D−·(a+1) ≥ T excludes it.
* **Trigamma.** The [psi integral](https://dlmf.nist.gov/5.9) differentiated
  at a > 0 gives the Laplace transform of t/(1−exp(−t)). For t > 0 this
  integrand factor lies between 1+t/2 and 1+t/2+t²/12. To check both
  inequalities set u=t/2 and compare u cosh(u) to sinh(u) and
  (1+u²/3)sinh(u) term by term. Integration gives
  1/(2a) < a ψ₁(a)−1 < 1/(2a)+1/(6a²). The check uses the looser
  upper bound 1/(2a)+1/(2a²) and compares with D+/T.
* **Dawson.** Substitute u=a²−t² in the [defining integral](https://dlmf.nist.gov/7.2.E5).
  For y=a² this gives 2aF(a) as the integral of
  exp(−u)(1−u/y)^−½ over [0,y]. For 0 ≤ v ≤ 1/2 the binomial series
  after 1+v/2 has remainder at most 3v²/4, since coefficients from
  degree two on are at most 3/8. On the second half the integral is
  at most 2y exp(−y/2). A lower bound uses 1+v/2+3v²/8 on the full
  interval. Its omitted integral beyond y is less than 4 exp(−y).
  Since y ≥ 2²⁸ these give
  1/(2y) < 2aF(a)−1 < 1/(2y)+2/y². Compare with D+/T and restore the sign.
* **exprel(−a).** The exact relative decrement is exp(−a).
  For a ≥ 34 this is below 2⁻⁴⁸. For 30 ≤ a < 34 it is below 27/2⁴⁸.
  Only 12 words satisfy D− ≤ 27. [The corpus generator](../tests/oracle/cases.py)
  independently enumerates and sends all 12 to Arb. The checker records
  the six crossings as explicit exceptions. Run both tests together.

## One FMA for two Gaussian log tails

With a ≥ 2²³ write the desired magnitude as s/2 + c, with s=a² for
−log Φ(−a) or s=2a² for −log erfc(a). The [normal tail bounds](https://dlmf.nist.gov/7.8)
follow by integrating by parts. For density φ, the upper bound is
Φ(−a) < φ(a)/a and the lower is Φ(−a) > φ(a)/(a+1/a), since the
remainder integral is at most Φ(−a)/a². For the first function c thus lies
between log(a√(2π)) and that value plus log(1+1/a²). For the second,
use erfc(a)=2Φ(−a√2), giving log(a√π) and that value plus log(1+1/(2a²)).
The following strict intervals hold for either correction.

| a | a divisible by | 2c |
|---|---:|---|
| [2²³, 2²⁴) | 1 | (32, 36) |
| [2²⁴, 2²⁶) | 2 | (32, 40) |
| [2²⁶, 2²⁷) | 8 | (32, 64) |
| [2²⁷, 2¹²⁸) | 16 | (32, 256) |

In doubled units every relevant binary32 midpoint is a multiple of 256.
No such multiple lies in s plus the open interval in the last column.
For instance, square residues modulo 16 are 0, 1, 4 and 9, so the first
interval cannot reach one. Thus replacing c by 17 keeps every rounding
decision, including overflow. Dropping c altogether fails even for exact
square midpoints. A single fused operation with addend −17 avoids both
the original intermediate overflow and any logarithm evaluation.

[TailFMA.log_cdf and log_erfc](../AsIf/Optimizations/TailFMA.lean)
prove these branch expressions for every magnitude word from
`4b000000` through `7f7fffff`. For x = −a the expression is
`fma(mul(-0.5,x),x,-17)`. For x = a it is `fma(-x,x,-17)`.
The conclusion places the exact output word of the modeled RNE
operations in the unique [ShiftedLog rounding cell](gaussian-rounding.md#uniform-large-tail-proof),
including the overflow case. No factor or per-input estimate is a
hypothesis. The analytic identities defining the specification, compiler
translation, actual hardware, exception flags and behavior outside these
branches remain separate questions.

The independent integer check brackets the correction up
to exponent 25. From exponent 26 the smallest nonzero gap in doubled
units is at least 64 and then at least 256.

## Corrections and replay

The corrected [CPU implementation](../kernels/x86_64/math_core_cr.h)
and [Metal implementation](../kernels/metal/asif_math_core_cr.metal)
use truncation in the tiny J₁ range and the two fused log formulas.
In the four reciprocal kernels the leading term is obtained by division.
Where the correction can matter, T is 2⁴⁸. Since 0 < D± < 2m, a
32-bit wrapping multiply recovers the entire distance. The implementation
uses that distance to choose a neighboring word. At a binade boundary the
significand for the leading term in these units is 2²⁴. The guards avoid
using this representation once a correction is too small to matter.

For exprel, extending the interior algorithm to −34 removed the original
six errors but created a new one. At `c2069913` it gave `3cf37372`,
one below the correct `3cf37373`. That experiment can be repeated by
changing the baseline cutoff from −30 to −34 and running
`./build/oracle exprelf c2069913` after rebuilding. Of the 12 possible
crossings, exactly those with D− = 1 and a < 32 need a decrement.
The corrected branch uses that predicate and keeps the original cutoff.

On z the [new sweep](../tests/oracle/evidence/tails-corrected.txt)
found no errors and no undecided cuts across the same 6,401,556,480
function/word pairs. The inherited result was 16,403,370 wrong pairs.
Both counts refer only to the ranges above. Each function later passed a
[full-domain sweep](math-audit.md#full-scalar-sweeps-on-z). The
[regression file](../tests/oracle/regression.vectors) includes every
mismatch from the initial independent sample, the failed experiment,
five evaluation-order witnesses and one ordinary input per function.
`make oracle-recheck` in the oracle shell recomputes its expected words.
