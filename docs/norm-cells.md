# Which binary32 norms survive widening?

[Method](methodology.md) · [Earlier counterexample](hypot-audit.md) · [Run the census](running.md#norm-census) · [Timings](hypot-results.md)

Consider this way to compute the length of a two-dimensional vector.

```c
double s = (double)x * x + (double)y * y;
double r = sqrt(s);
return (float)r;
```

The products are exact. Can a program that keeps both `s` and `r`
and discards the inputs still return the correctly rounded norm?

## Three inputs with the same intermediates

Try the following [three pairs](../tests/oracle/norm_quick.py). All the
words in the input and output columns are binary32 encodings. The
signed residual is the exact squared length minus the squared midpoint,
in units of $2^{-48}$.

| $x$ | $y$ | Residual | Cast of `r` | Nearest, ties to even |
|---|---|---:|---|---|
| `3f80010f` | `39b505b3` | $-99543/4^{11}$ | `3f800110` | `3f80010f` |
| `3ef0f2f0` | `3f61e3c1` | 0 | `3f800110` | `3f800110` |
| `3f7fd774` | `3d13c842` | $1/64$ | `3f800110` | `3f800110` |

The binary64 sum is always `3ff00043e047fc10`. The root is always
`3ff00021f0000000`, halfway between the two answers. No rule on the
two saved words can separate the first case from the other two.
[Replay this with rational arithmetic](review.md#arithmetic).

One additional bit suffices. Keep whether to change the tie decision.
It can be computed before discarding the two products. On a midpoint,
compare the smaller product with the rounded difference between the
squared root and the larger product. [The proof of the correction](../AsIf/Optimizations/HypotMidpoint.lean)
explains why this comparison works even with rounded subtraction.
The [implemented shortcut](../kernels/hypot_midpoint.h) tests alignment
of a wider class of roots and moves at most one binary64 word. The
[earlier audit](hypot-audit.md#narrowing-at-representable-boundaries)
explains why that is safe.

## How often does that bit matter?

Use nearest-even at each step, exact widening, gradual underflow and
the correctly rounded binary64 square root. Compare the result word with
rounding the real norm once. For nonfinite arguments the model uses the
same dispatch on both sides, with infinity taking priority and a fixed
quiet NaN otherwise. It observes no flags, traps, `errno` or timing.
The [native experiments](#what-the-binaries-returned) concern finite
inputs only.

Call an input a **hit** when the binary64 root is a binary32 rounding
boundary. The hit can be a true tie or it can come from strictly either
side of the cut. [Only hits can disagree](../real/AsIfReal/HypotErrors.lean).
Every cut and its square are exactly representable in binary64.
Monotonicity of rounding and of square root prevents a strict crossing
without landing on the cut. The tie decision can then go the wrong way.

These are the [recorded counts](../tests/oracle/evidence/norm-cells.json)
from [two searches](#two-enumerations) with different iteration spaces.
One unordered pair of positive magnitudes yields eight calls by exchanging
the legs and choosing both signs. No hit has a zero leg or equal legs.

| Set | Unordered magnitude pairs | Signed, ordered calls |
|---|---:|---:|
| Exact norm below the cut | 93,426,107 | 747,408,856 |
| Exact tie | 3,092,255,815 | 24,738,046,520 |
| Exact norm above the cut | 811,008,538 | 6,488,068,304 |
| **All hits** | **3,996,690,460** | **31,973,523,680** |
| Wrong after the cast | 452,346,635 | 3,618,773,080 |
| Hit with a subnormal input | 12,274,104 | 98,192,832 |
| Hit at the overflow boundary | 2 | 16 |

The last three rows are subsets. Both overflow pairs are exact ties.
The [Lean counting theorem](../real/AsIfReal/HypotCounting.lean)
reduces the number of wrong results on **all** binary32 input words to a
sum over a complete finite set of integer tuples. Lean proves the reduction
and the existence of that set. The totals come from executing the searches.
The proof does not check the search programs or the resulting file.

## The best possible answer with less information

Suppose we can replace the final cast by an arbitrary lookup. How far
can that go? Group the hits by the retained binary64 word. Within a group
every exact answer must be one of the same two neighboring binary32 words.
Write $L$ and $U$ for their frequencies. Always returning the more
frequent answer costs $\min(L,U)$ mistakes. Every other choice costs
at least as much. [The finite theorem](../real/AsIfReal/ObservationLoss.lean)
proves this bound, attainment, monotonicity on forgetting information and
the equivalence between zero minimum loss and a sufficient observation.

The [group counts](../tests/oracle/evidence/norm-cells.json) use one
vote per unordered pair at its **actual scale**. The sum determines the
root, so keeping both words has the same cost as keeping the sum.

| Count | Root only | Sum or both |
|---|---:|---:|
| Groups always requiring the lower word | 457,289,790 | 556,127,977 |
| Groups always requiring the upper word | 814,760,170 | 989,804,308 |
| Groups requiring both answers | 208,450,607 | 122,545,366 |
| Input pairs in those ambiguous groups | 822,060,751 | 447,190,989 |
| **Minimum mistakes over all groups** | **231,906,128** | **131,033,992** |

A group containing both answers can cost far fewer mistakes than its
size. The last row sums the smaller frequency separately in each group.
Outside the hit set the cast is already correct and has a different
root. An optimal lookup can keep the cast there. These are sharp counts
for uniform weighting of input pairs. Workload frequencies and the
cost of storing a lookup table are separate questions.

The [grouping program](../tests/oracle/norm_view.cpp) sorts normalized
records and accumulates frequencies as new scales become possible.
The [independent counter](../tests/oracle/norm_loss.py) reconstructs
the staged rounding with integers and updates a whole suffix of
scales on each insertion. The [small fixture](../tests/oracle/norm_quick.py) expands
the input pairs literally, including all three rows above.

## From the words to an integer search

**Choose a cut.** Put $P=2^{24}$. For a normal lower neighbor in the
binade $[2^e,2^{e+1})$, write $j=e+126$ and $u=2^{j-150}$. The
midpoint is $ku$ for an odd $P<k<2P$. The lower word is
$j\,2^{23}+\lfloor k/2\rfloor$. The virtual successor of the largest
finite word represents $2^{128}$. Rounding to it gives infinity.
[The grid proof](../real/AsIfReal/HypotGrid.lean) also covers the
transition to the smallest normal.

A cut with a subnormal lower neighbor cannot occur. In units of the
least subnormal, the exact squared input sum is integral. The squared
cut $(i+1/2)^2$ lies strictly between $i(i+1)$ and $i(i+1)+1$.
Both integers are exactly representable in the wide format and leave
enough space to keep the rounded root off the cut.
[The low range proof](../real/AsIfReal/HypotLow.lean) checks the
inequalities, including $i=0$.

**Find the window.** Let $X,Y$ be the magnitudes in units of $u$ and
put $\Delta=X^2+Y^2-k^2$. The exact condition for a hit is

| Squared cut | Binary64 spacing near $k^2$ | Accepted residual |
|---|---|---|
| $k^2<2^{49}$ | $1/16$ | $\lvert\Delta\rvert<3/32$ |
| $k^2>2^{49}$ | $1/8$ | $\lvert\Delta\rvert\le 1/16$ |

The two root boundaries are $k\pm2^{-29}$. Squaring them admits
the center and displacements of $1/16$ to either side, but excludes
displacements of $1/8$. In the first row the outermost admitted sum
has odd low bit, so a tie with the next sum loses. In the second row
only the center is admitted and ties go to it.
[The window equivalence](../real/AsIfReal/HypotWindow.lean) starts
from the actual two roundings. A [mutation](../tests/mutations.py)
replacing the inclusive comparison with a strict one already fails
at precision six.

**Choose the legs.** At least one leg is at least $P/2$ and is
therefore integral. At or above $P$ every leg is even. If both are
integral the window forces equality and exactly one leg is odd.
Call the odd leg $Y$. Otherwise call the fractional leg $Y$.
This gives a unique orientation

$$
Y=n/2^d,\qquad 0<n<P,\qquad n\ \text{odd},\qquad 0<X<k,\qquad X\ \text{integral}.
$$

$X$ need not be the larger leg. It can be odd below $P$.
Since $k^2-X^2\ge 2k-1>2P$, the window implies $Y^2>2P$ and
$d\le11$. The quarter-unit residue at $d=1$ rules out that case.
Given $n,d$, the nearest integer $m$ to $Y^2$ must satisfy

$$
m=(k-X)(k+X).
$$

These are [integer consequences of the window](../real/AsIfReal/HypotLegs.lean).
Each divisor pair $a<b$ of product $m$ determines $k=(a+b)/2$ and
$X=(b-a)/2$. Check parity, range, representability and the window in
the table. Conversely every accepted tuple gives one unordered input
pair for each $d+1\le j\le253$. The lower limit keeps the odd numerator
representable on the subnormal grid. This also rules out $j=0$.
[The census proof](../real/AsIfReal/HypotCensus.lean) shows that the
construction covers all hits, that two tuples cannot describe the
same input and that there are exactly $253-d$ scales.

**Decide the error.** The cast of the root selects the lower word when
$k\equiv1\pmod 4$ and the upper word when $k\equiv3\pmod 4$. The
first choice fails for $\Delta>0$ and the second for $\Delta<0$.
Equality agrees with the cast. Each wrong tuple contributes $8(253-d)$
calls, each off by one word. The [proof for raw inputs](../real/AsIfReal/HypotCounting.lean)
checks disjointness after applying scales, both signs and both orders.

## Two enumerations

A missing row could pass a check of every emitted row. Reproduce the
set by starting from different coordinates.

1. [Fix the numerator and denominator](../tests/oracle/norm_cells.cpp).
   Visit 100,663,296 $(d,n)$ pairs. Filter by the gap from the nearest
   integer and necessary conditions on $m$. Enumerate the divisor pairs
   with FLINT and test the reconstructed legs.
2. [Fix the cut](../tests/oracle/norm_cross.cpp). Generate the integral
   solutions by primitive Pythagorean triples and odd multiples. For
   fractional solutions use $Y=N/2^s$ with $P/2\le N<P$. For every
   odd $k$ enumerate representable $X$ in the ranges
   $P^2/4^{s+1}\le k^2-X^2<P^2/4^s$ for $s=2,\ldots,11$.
   The endpoints are integers. With $t=(k^2-X^2)4^s$, a vector square
   root proposes $N$. Check $-N<t-N^2\le N$ for every proposal.
   This certifies the closest integer to $\sqrt{t}$. A hit must have
   $\lvert t-N^2\rvert<4^s/2$, which leaves at most that one candidate.
   Round the sum as an integer, test the squared root boundaries and
   reduce the numerator. The [run](../tests/oracle/evidence/norm-cells.json)
   checked 8,388,608 cut coefficients and 1,571,764,185 fractional search
   positions. It counts active lanes after the integer check. A skipped
   interval can matter to coverage even when it emits no rows.

[Acquisition](../tests/oracle/norm_run.py) compares the sorted files
byte for byte. Both contained 15,847,419 rows, of which 12,222,355
were genuine ties. The format is four little-endian unsigned 32-bit
fields $(d,n,k,X)$ in strictly increasing lexicographic order. The
253,558,704 bytes have SHA-256
`43a3968daf1019876199d0ce2cd9bd1fd92c7bf855474299c6c222cad47444a6`.
The [record](../tests/oracle/evidence/norm-cells.json) preserves group
counts, witnesses, source and binary digests, versions and commands.
Regenerate the stream locally.

The searches share normalization and scale assumptions. In addition to
the proofs, [an integer grid](../tests/oracle/norm_check.py) checks
precisions 3 through 10 with unbounded exponents and wide precision
$2p+5$. The [short test](../tests/oracle/norm_quick.py) finds 713 hits,
636 ties and 34 errors. The tie counts by precision are 1, 3, 5, 18,
30, 76, 155 and 348. Compare the midpoint counts in
[Jeannerod, Louvet, Muller and Panhaleux, section 10](https://perso.ens-lyon.fr/jean-michel.muller/midpoints_TC_publies.pdf#page=12).
The [MPFR checker](../tests/oracle/norm_mpfr.cpp) checks each supplied
binary32 row using direct 24-bit rounding, the direction of the 25-bit
rounding and the staged 53-bit calculation followed by the cast.
A separate check starts from the raw words of the first host mismatch.

## How an error report can hide every failure

For a wrong answer, measure error in the spacing between the two
neighbors. Every wrong case has finite neighbors. The error is

$$
\frac12 + \frac{\left|\sqrt{X^2+n^2/4^d}-k\right|}{2}.
$$

[The integer search for extrema](../tests/oracle/norm_extrema.py)
takes the integer square root after scaling the squared argument by
$2^{192}$. It checks strict inequalities on both sides of each root.
For the integer $q$ in the table the error lies strictly between
$1/2+q\,2^{-97}$ and $1/2+(q+1)2^{-97}$. Each winning interval has
one normalized row in the [recorded stream](../tests/oracle/evidence/norm-cells.json).

| Error | $(d,n,k,X)$ | $q$ | Calls |
|---|---|---:|---:|
| Smallest above half | $(11,14680063,25690109,25690108)$ | 367640828839585 | 1,936 |
| Largest | $(10,13271519,16797375,16797370)$ | 220949076107728077587 | 1,944 |

Even the largest error is below 0.5000000014 ulp. To eight decimal
places **every wrong result prints as 0.50000000 ulp**. Compare result
words or use a strict integer bound before formatting a report.

## What the binaries returned

The [Linux census](../tests/oracle/evidence/norm-cells.json) ran at
`7a459414` with Clang 23.1.5, FLINT 3.6.0 and MPFR 4.2.2. For every
row at every scale, [the driver](../tests/oracle/norm_live.cpp)
constructs both orders and four sign combinations. It checks each
input and the computed sum and root. The exponent of the returned
root must match the ordinal of the completed packet. Replaying a
scale twice in place of its neighbor must fail.

Each such packet has a common expected result. Broadcasting one lane
would pass. A separate set of 512 lane tests rotates eight distinct
answers through the vector, including corrections in both directions.
[Thirteen controls](../tests/oracle/norm_quick.py) include a broadcast,
an omitted rotation and a repeated scale. The vector result applies
to the tested lane arrangements. It leaves other arrangements open.

The [C translation unit](../tests/oracle/norm_packet.c) also calls the
system `hypotf`. In a second build the comparison column changes from
the earlier scalar guard to the pinned [CORE-MATH implementation](https://gitlab.inria.fr/core-math/core-math/-/blob/df4d068f2408344133a0963b08b80ef6b0752fd2/src/binary32/hypot/hypotf.c).
The two [platform runs](../tests/oracle/norm_port.py) used the same
stream and input schedule.

| Build and record | Matches direct rounding on the hit set | Matches the plain cast on the hit set |
|---|---|---|
| [Ryzen 9 9950X, Clang 23.1.5](../tests/oracle/evidence/norm-linux.json) | Corrected scalar, AVX-512, CORE-MATH | glibc 2.44 |
| [Apple M5 Pro, Apple Clang 21](../tests/oracle/evidence/norm-apple.json) | Corrected scalar, NEON, CORE-MATH | macOS 27.2.1 system library |

The host mismatch count equals the plain cast's mismatch count. On
every host mismatch the output equals the plain cast. Together these
two checks imply equality on the entire hit set. They do not identify
the algorithm in either library or measure its behavior outside this
set. In particular, [glibc's accuracy goals](https://sourceware.org/glibc/manual/latest/html_node/Errors-in-Math-Functions.html)
allow small errors for this function.

The first discrepancy in file order has inputs `02003a14` and `00005a97`.
Both hosts return `02003a14`. Direct rounding gives `02003a15`.
[The reader](../tests/oracle/norm_record.py) derives the input without
reading the stream. At $d=2$, while $32P<n^2<64P$, only $k-X=1$
fits. A hit requires $n^2=16(2k-1)+1$. An error needs $k\equiv1$
modulo four, hence $n^2\equiv17$ modulo 128. The first solution is
$n=23191$. The first scale is $j=3$.

## Relation to prior work

Earlier work studies [exact midpoints](https://perso.ens-lyon.fr/jean-michel.muller/midpoints_TC_publies.pdf)
and [accurate norm evaluation](https://arxiv.org/abs/1904.09481).
The [earlier experiment here](hypot-audit.md) already gave a family
of failing inputs and a correction. This study asks a different
question. After retaining just the wide sum and root, how many mistakes
are unavoidable even with the best possible decision rule? The two
searches count exact ties and spurious midpoints together so that they
can answer it. The count depends on the rounding sequence, the input
domain and which words survive.
