# How far does a single multiply implement sinπ?

For nonnegative binary32 inputs, the first failure of a particular
linear rule is also an obstruction to **every** fixed rational
coefficient in that rule. Let RN be binary32 round-to-nearest with
ties to even and gradual underflow. The multiply inside RN is exact.
Set

```
A = 0x1921fb54442d
C = A / 2^43
```

For every magnitude word below `0x33fc1538`, including subnormals
and zero, the rule is RN(Cx). Its exact scope in Lean is given below.
Here are the decisive cases. The independent adaptive
[oracle](math-audit.md) gives the indicated sine words.

| Input | sinπ | RN(Cx) | Why this input matters |
|---|---|---|---|
| `003f054e` | `00c5fc46` | `00c5fc46` | Requires rounding up at a particular scaled cut |
| `00839c0d` | `014ebb59` | `014ebb59` | Rules out the next larger 42-fractional-bit multiplier |
| `33fc1537` | `34c5fc45` | `34c5fc45` | Last magnitude in the initial interval |
| `33fc1538` | `34c5fc45` | `34c5fc46` | Requires rounding down at the first input's cut |

The last input is 2¹⁰⁴ times the first. The adjacent destination
pairs also differ by that exact scale. The lower endpoint is odd in
both pairs. Thus even a tie gives the same choice twice. The required
choices disagree. This obstruction needs no assumption about the
accuracy of a proposed coefficient. Patching exceptions, doing
additional rounding, or using a nonlinear function changes the problem.

The coefficient also uses the smallest possible number of binary
fractional bits for this interval. With 42, every coefficient is
at most `0xc90fdaa2216 / 2^42` or at least `0xc90fdaa2217 / 2^42`.
The first group misses the first row, the second group misses the
second row. This is a precision result for the coefficient. It gives
no lower bound on instruction count.

## What Lean checks

[The separation proof](../AsIf/Optimizations/TinySinPi.lean) defines
π by Euler's positive rational prefixes for 4 atan(1). For p such a
prefix, evaluate the alternating Taylor prefix for sin(px)/(px),
in nested form, and multiply it by p to get a coefficient. This
also defines the value at zero.

* `pi_enclosure` contains every sufficiently late π prefix in
  [K/2⁶²,(K+1)/2⁶²], K = `0xc90fdaa22168c234`. The checked enclosure
  uses the ratio bounds on the series. `ordinary` proves that the
  truncated subtraction of naturals never clips a negative result.
* `enclosed` gives a closed rational box for the coefficient uniform
  over **every** sine prefix, including the linear term alone.
  `same` proves that every member rounds to the same word after
  multiplication by the input, all the way down to zero.
  `all_smaller` composes those facts. No enumeration of input words
  occurs in the proof.
* `sharp` uses the cubic term and a bounded remainder at the first
  failure. Every sine prefix from that term onwards rounds down.
  `no_extension` and `no_shorter` give the incompatible-cut and
  precision arguments above.

These are the project's rational-sequence semantics. Closed boxes
with strict separation provide room for taking limits. The external
analysis needed to interpret them as real sine is the identity of
Euler's expansion with arctan, the sine power series and continuity.
Lean here does not import a separate real analysis library or prove
those identities. Signed reflection, the cosine path, directed
rounding, exceptions and hardware flags lie outside these theorems.

## Why a uniform absolute error estimate is insufficient

Write x = m·s, with m the integer significand and s its spacing.
A rounding cut between adjacent outputs with lower significand h
and spacing u has ratio to the input (2h+1)u/(2ms). Cuts below
the input are trivial. Otherwise u/s is a power of two with
nonnegative exponent. The remaining cuts are rational with
restricted numerator, denominator and parity.

The ratio sin(πx)/x is between π(1−(πx)²/6) and π on this
interval. The formal envelopes use rational bounds for π. Each
range has a common upper cut 5419351/1725033. These lower cuts
leave room for the cubic error.

| Upper input word, excluded | Upper bound for x | Lower cut |
|---|---|---|
| `33800000` | 2⁻²⁴ | 42208400/13435351 |
| `33a7d8c0` | 11000000/2⁴⁷ | 31369698/9985285 |
| `33fc1538` | 2⁻²³ | 50754286/16155591 |

The key lemma `neighbors` expresses an interior fraction between
a/b and c/d with bc−ad = 1 as (aU+cV)/(bU+dV) for positive
integers U,V. In the last range the difficult spacing ratio is four.
The candidate is twice an odd numerator divided by m. For the
half-ratio the basis is 4846147/3085153 and 5419351/3450066.
Numerator parity and size, together with m < 16520504, force
U+V = 5 and V ≤ 2. This leaves the claimed gap. At U = 2 and
V = 3 the forbidden denominator 16520504 is reached exactly.

## Integer implementation

[The word proof](../AsIf/Optimizations/SinPiWord.lean) decomposes
mA into 16-bit pieces and the low 13 coefficient bits. It keeps
floor(mA/2⁴²). Two significand comparisons select an output shift
of zero, one or two. One guard bit suffices because `off_midpoint`
excludes exact ties. The final addition absorbs carries across
exponent boundaries. No normalization loop is needed for subnormals.

`intermediates` and `fits` bound unsigned intermediates below 2³².
`product`, `correct` and `verified` connect that straight-line natural
number computation through the rounding grid to the prefix result.
This is a model of the arithmetic. The Lean kernel does not parse
JAX, verify XLA lowering or inspect machine code.

## Relation to existing work

[LLVM libc sinpif](https://codebrowser.dev/llvm/libc/src/math/generic/sinpif.cpp.html#58)
already uses a binary64 π multiply below `0x33cd01d7` and cites an
exhaustive test. Its evaluation order includes intermediate rounding.
[CORE-MATH sinpif](https://gitlab.inria.fr/core-math/core-math/-/blob/df4d068f2408344133a0963b08b80ef6b0752fd2/src/binary32/sinpi/sinpif.c)
uses a binary64 cubic for small inputs.
[Brisebarre and Muller](https://www.acsel-lab.com/arithmetic/arith17/papers/ARITH17_Brisebarre.pdf)
use continued fractions to analyze correctly rounded multiplication
by constants with FMA. Here the coefficient must also absorb the
nonlinear sine error, including for subnormal inputs. Linearization
and rational separation are known techniques. Whether the exact
initial interval, the obstruction and the coefficient width appear
in earlier work is unresolved. We claim no priority.

## Executable check

The [JAX implementation](../kernels/tpu/binary32_jax.py) uses the
integer rule strictly below the boundary. At equality it calls
the regular reduced polynomial. On the Ryzen 9 9950X, JAX 0.12.1
CPU, x64 disabled, the [JIT comparison](../tests/cross/jax_tiny.py)
visited each magnitude from zero through `33fc1538`, **including**
that endpoint, with both signs. All 1,744,317,042 inputs agreed per
function. For sine the expected negative result is the sign reflection
of the [scalar C result](../tests/cross/tiny.c) at positive magnitude,
including −0. Cosine is +1 throughout. The little-endian stream of
positive sine results has SHA-256
`ea553d0471489de15cd003d0cb511e1403302f999fe5be14db8eb97998e52cc0`.

The C test also checks an exact 128-bit product rounded once and
a binary64 π multiply converted to float. They agree with each
other at every magnitude tested. Both differ from the scalar
sine at precisely the final magnitude. The scalar polynomial
implementation has a [separate all-input interval replay](../tests/oracle/evidence/full/index.tsv)
for `sinpif` and `cospif`. The JAX comparison reuses that scalar
implementation. It does not itself run an interval oracle. See
[replay commands](running.md#small-angle-sine).
