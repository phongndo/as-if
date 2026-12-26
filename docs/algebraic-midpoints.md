# Can an approximate reference hide the wrong word?

[Method](methodology.md) · [Second reference](math-audit.md#a-second-reference-for-the-other-64-functions) · [Replay](running.md#second-reference)

Suppose a library returns a candidate word. To accept it we only need
to know whether the exact result is inside the word's rounding interval.
An approximation to the value can answer that question. There are also
ways to answer it without approximating the value at all.

Take `softsignf` at input `80008021`. Write $a=32801\,2^{-149}$.
For this magnitude the exact answer is $a/(1+a)$.
[The second reference](../tests/oracle/second.h) takes the integer part
in units of $2^{-220}$ and, when a remainder exists, adds half a unit.
Since $0<a^2/(1+a)<2^{-220}$, that gives $a-2^{-221}$. Both precision
requests in the margin experiment use the same surrogate. Their difference
is zero despite a nonzero error. Both give the correct binary32 magnitude
here. The example is the first input of the
[independent panel](../tests/oracle/second_midpoints.py).

This is why the archive calls the diagnostic `precision_delta`. A similar
limitation applies to `sinh_over_xf`, whose formula clamps very large
magnitudes to 4096. The clamp keeps the output at infinity. A small
difference between two precision settings says little about the real value
of the function beyond that point.

## What does a verifier have to learn?

Erase the sign for the moment. Write $c_i$ for the cut between the
nonnegative words $i$ and $i+1$, using the virtual successor $2^{128}$
above the largest finite binary32 value. In round-to-nearest, ties to even,
a finite candidate $m$ owns its lower and upper cuts if $m$ is even, and
neither if it is odd. Zero has no lower test. The sign of the returned
word, including a rounded zero, is a separate observation.

A query at any cut returns one of less, equal or greater. A verifier must
work on **every nonnegative real**. At the exact value represented by a
nonzero finite candidate, both neighboring cuts must be queried on that
path. If the verifier skipped one, an adversary could move just beyond that
cut without changing any answer it received. The argument still applies to
an adaptive choice of indices. At zero only the upper cut is necessary.
[The Lean verifier and lower bound](../real/AsIfReal/RoundingCell.lean)
give a sharp worst case even for the final finite word. With a restricted
set of possible values the lower bound can decrease.

## Evaluate the signs directly

Let $a=|x|$ and $b$ be a positive cut. The table gives an expression with
the sign of $|f(x)|-b$. A positive sign places the result above the cut.
For reciprocal cube root the sign of the original input is restored after
the comparison.

| Result | Condition on a nonzero finite input | Signed residual |
| --- | --- | --- |
| $x/(1+a)$ | either sign | $a-b-ab$ |
| $1/\sqrt[3]{x}$ | either sign | $1-ab^3$ |
| $1/\sqrt{1+x}$ | $x>-1$ | $1-(1+x)b^2$ |
| $\sqrt{1+x}-1$ | $x>0$ | $a-2b-b^2$ |
| $\sqrt{1+x}-1$ | $-1\le x<0$, $b\le 1$ | $a+b^2-2b$ |
| $\sqrt{1+x}-1$ | $-1\le x<0$, $b>1$ | always negative |
| $\sqrt{1+x^2}$ | either sign | $1+a^2-b^2$ |
| $1/\sqrt{1-x^2}$ | $a<1$ | $1+a^2b^2-b^2$ |

**Try deleting the branch at one.** At $x=-1$ the magnitude is one.
For $b>1$ the unguarded expression is $(b-1)^2>0$. It would put the
answer on the wrong side of every such cut. The
[real equations](../real/AsIfReal/AlgebraicSide.lean) factor each
residual as a positive multiplier times the difference from the cut,
then use the two signs to prove the exact rounding decision.

[The implementation](../tests/oracle/second_bounds.h) stores a nonnegative
integer and a power of two for each term. A product of three cuts and the
input needs at most $3\cdot25+24=99$ significant bits. Exponent distance
can be much larger. For $u+v-w$, put the addend with the
larger leading exponent first. Either order works on a tie. Compare
the leading exponents of $u$ and $w$. When these can cancel,
align just those two terms, subtract
and compare the remaining difference against $v$. This preserves a tiny
addend that a floating-point sum could discard. The proof covers the
equations. The compiled integer implementation is checked separately.

## Which equalities can occur?

For the five functions other than `hypot1f` the cut equations have no
solutions on these domains. Write $a=A/2^{149}$, $b=Y/2^{150}$. An
odd divisor of a power of two is one. This rules out the reciprocal
roots once we also exclude the very first cut. For `softsignf` and
`sqrt1pm1f` the odd part of $Y$ would have to divide the input significand.
Its size would force $Y$ itself to be odd. Substitution gives an impossible
odd divisor or an odd square equal to an even difference. See
[the integer argument](../real/AsIfReal/AlgebraicCuts.lean) and
[the instantiation on words](../real/AsIfReal/AlgebraicWords.lean).

For $\sqrt{1+a^2}$ there is a stronger classification. Allow unbounded
exponents, any nonnegative dyadic input, and precision $p$ including
the leading bit. The result is a normal midpoint exactly when

$$
p=2n,\qquad n>0,\qquad a=\frac{2^{2n}-1}{2^{n+1}}.
$$

For $a=0$, $y=1$ is exact. For $a>0$, if $y=\sqrt{1+a^2}$ is
dyadic then the two positive dyadics $y+a$ and $y-a$ multiply to
one. They must be reciprocal powers of two with $y+a=2^n>1$. Hence
$y=(2^{2n}+1)/2^{n+1}$. Its odd numerator fixes the midpoint precision.
[The proof](../real/AsIfReal/HypotTie.lean) also checks the actual
binary32 cuts. The two signed words `44ffffff` and `c4ffffff` give
$y=2048+2^{-13}$, the cut above `45000000`. The lower word is even.
Precision 53 has no normal midpoint of this form. This statement concerns
a unit leg. For two variable legs see the [norm census](norm-cells.md).

## Count every decision

The [archived comparison](../tests/oracle/evidence/second-full.json)
applies the integer test to **every** regular argument of the six
functions, including those a block calculation can settle. These counts
overlap the other reference's coverage.

| Entry | Regular arguments | Ties |
| --- | ---: | ---: |
| `softsignf` | 4,278,190,078 | 0 |
| `rcbrtf` | 4,278,190,078 | 0 |
| `hypot1f` | 4,278,190,078 | 2 |
| `rsqrt1pf` | 3,204,448,254 | 0 |
| `sqrt1pm1f` | 3,204,448,255 | 0 |
| `lorentz_gammaf` | 2,130,706,430 | 0 |
| **Total** | **21,374,173,173** | **2** |

The test excludes both signed zeros, nonfinite inputs, poles and
arguments outside the real domain. It includes $-1$ for `sqrt1pm1f`.
For magnitude and sign together the archive records zero rejections.
The [reader](../tests/oracle/second_record.py) checks the domain counts,
the number of equalities and the two witness words.

**Challenge a false acceptance.** A separate [Python calculation](../tests/oracle/second_midpoints.py)
uses an integer grid of spacing $2^{-150}$ and integer roots. It generates
187,716 candidate rows for 12,360 function and input pairs. Compare both
cut signs, the sign rule and the final verdict. The
[recorded panel](../tests/oracle/evidence/second-full.json) includes 10,241
accepted candidates, 97,006 rejected finite candidates, 61,446 nonfinite
candidates and 19,023 rows outside the regular domain. This is a sample
of possible wrong candidates. The sweep checks the one candidate actually
returned on each input. Both experiments observe result words only.
