# How small can a vector exponential be?

[Replay](running.md#binary32-exponential) · [Array experiment](../benchmarks/exp-plan.md) · [Degree certificates](../tests/kernels/expf/design.py) · [Related accuracy audit](math-audit.md)

There are two useful contracts for an optimization of `expf`. One
preserves existing results, including errors in the selected library.
The other computes the nearest binary32 value to the real exponential.
They disagree even on ordinary finite arguments. For example, on
`0xbe3c5000` the measured glibc FMA path returns `0x3f54ff41` and
direct rounding gives `0x3f54ff42`.

## Observations

Observe each returned word, in place in the output sequence. Work in
round-to-nearest with ties to even, gradual underflow and masked traps.
Both input zeros map to one. Negative infinity maps to positive zero
and positive infinity to itself. Quiet NaNs by setting bit 22, preserving
the remaining bits. This last rule is a convention for the experiment.
Flags, traps, `errno`, interposition and timing as a side channel are
outside the contract. No library replacement by name alone follows.

On an AMD Ryzen 9 9950X we compared [two widths of each implementation](../tests/kernels/expf/methods.c)
on all 2³² inputs, once in raw order and once in mixed vectors. Both
Clang 23.1.5 and GCC 16.2.0 compiled the four-lane code for x86-64-v3
and the eight-lane code for x86-64-v4. The comparator was built separately
for baseline x86-64. No LTO, reassociation or implicit contraction. The
[ledger](../tests/kernels/expf/ledger.py) checks the complete matrix
and the [collector](../tests/kernels/expf/collect.py) records processor,
source, object and library identities.

| Implementation | Different from RN32 | Different from scalar glibc |
| --- | ---: | ---: |
| `__expf_fma` at offset `0x96e60` | 170,648 | 0 |
| [Vector cubic](../kernels/x86_64/expf_fma.h), both widths | 170,648 | 0 |
| [Fitted polynomials](../kernels/x86_64/expf_round.h), every size and width | 0 | 170,648 |
| Earlier `as_if_expf_cr` and `as_if_expf_avx512` | 0 | 170,648 |
| Scalar `(float)exp((double)x)` | 0 | 170,648 |
| glibc vector binary32 `expf`, 8 and 16 lanes | 94,814,606 | 94,855,680 |

These are separate word comparisons, per implementation and per run.
Identical error counts would not establish pairwise identity. The
glibc binary32 vector calls missed direct rounding by at most three
steps in positive encoding order. The scalar cubic missed by at most
one. Results support specific binaries, calling shapes and lane layouts.
Other library versions, all possible lane combinations and the full
source-to-machine semantics remain open.

The timing names distinguish these contracts. `fma8` is the
[32-factor cubic](../kernels/x86_64/expf_fma.h) matching the scalar FMA
dispatch, including its 170,648 differences from nearest rounding.
`rn8x8` is an [eight-factor degree-six fit](../kernels/x86_64/expf_round.h)
for the direct-rounding contract. Neither comparison licenses using one
of these implementations as a bitwise substitute for the other.

### Reference and coverage

At each of 553,648,128 encodings with magnitude in [2⁻²⁶,128), the
[MPFR oracle](../tests/kernels/expf/oracle.c) encloses the real answer
by rounding down and taking its successor, unless exact. It narrows both
endpoints directly to binary32. It doubles precision from 64 bits if
they disagree and fails if unresolved at 2,048. Four boundary evaluations
and monotonicity justify the outer constant regions. The C comparator
handles infinity and NaN bits explicitly. Neither the host double
function nor a tuned polynomial supplies these answers.

Every shard contains 2²³ consecutive positions. For the mixed run, XOR
the high nine bits with `(316 * lane) mod 512`, leaving the low 23 bits
unchanged. This is an involution since lane is determined by the low
four bits. In particular, inputs of one sign and exponent no longer
fill a vector. A separate short test rotates difficult values through
all positions with misaligned starts. Portable CI checks the archive
and recomputes the degree witnesses. Retaining shard counts, sums and
maximal-distance examples permits coverage checks. The evidence of
equality is the executed comparison on each word. It depends on the
comparator, reference, compilers and hardware.

## Which FMA matters?

The [Arm scalar design](https://sourceware.org/legacy-ml/libc-alpha/2017-09/msg00538.html)
uses 32 factors and a cubic. The three polynomial coefficients here
come from [Arm optimized-routines v23.01](https://github.com/ARM-software/optimized-routines/blob/v23.01/math/exp2f_data.c)
under MIT. The factors are generated independently. A 2019
[PPC64 vector implementation](https://sourceware.org/legacy-ml/glibc-cvs/2019-q2/msg00269.html)
already targeted matching results. In 2020
[Zimmermann](https://sourceware.org/legacy-ml/libc-alpha/2020-02/msg00059.html)
reported the two counts and both inputs on glibc 2.31.
[Nagy](https://sourceware.org/legacy-ml/libc-alpha/2020-02/msg00118.html)
identified contraction as a likely cause. We reproduced this discrepancy
on one processor with two dispatch selections of glibc 2.44-57.

| Input | SSE2 at `0x7cae0` | FMA at `0x96e60` | MPFR |
| --- | --- | --- | --- |
| `0x4202422f` | `0x56fc9f1b` | `0x56fc9f1c` | `0x56fc9f1b` |
| `0xc27c65d9` | `0x11fa2992` | `0x11fa2993` | `0x11fa2992` |

A [direct process pair](../tests/kernels/expf/lib.c) compared all
outputs through a pipe, without a vector candidate. The SSE2 path
therefore has 170,646 errors. Neither count reproduces the 170,635
reported in the 2017 source comment. The two-word dispatch difference
alone cannot explain that gap. We have no record of the original
counting procedure.

We then tested [all 32 fixed contraction masks](../tests/kernels/expf/contractions.c)
on every word. The five choices are the biased multiply-add for the
index, the multiply-subtract for the residual and the three multiply-adds
of the cubic. The model uses the same clamp and scale table as the
candidate and compares to the independent scalar library call. The model matched the FMA dispatch everywhere if and only if
it fused the residual, regardless of the four other choices. Splitting it reproduced the SSE2 words everywhere.
Machine code for the selected glibc FMA path contains a scalar fused
subtract. This is a result for this reduction and expression tree.
Reassociation or changing constants would require a new check.

## A degree bound that permits the scales to change

Here is a narrower question than minimizing the instruction count of an
arbitrary exponential. Choose the number of factors $N=2^k$ and the
following reduction. Can we shorten a shared polynomial, allowing its
coefficients and the table to change together? Which conclusions survive
rounding of intermediate operations?

Let $I=\mathtt{0x171547652b82fe}\cdot 2^{-52}$ and $z=xNI$.
Round $z$ to the nearest integer $m$, then take
$n=\lfloor m/N\rfloor,\ j=m-Nn$. All rounding here breaks ties
to even. We consider three choices of residual, one fixed choice for
the whole function.

- $r=\operatorname{RN}_{64}(z-m)$ as in the kernels,
- $r=z-m$ in exact arithmetic,
- $r=\operatorname{RN}_{64}(z)-m$.

For the small set used in the lower bound, rounding $z$ to binary64
before the integer step gives the same $m$, and $|r|\le0.501$.
Use positive factors $S=2^nT_j$ and one polynomial
$P(r)=1+\sum_{i=1}^q c_i r^i$ independent of $j$. Let $Y$ denote
the actual value **before** the final binary32 rounding. Define
$e=Y/S-P(r)$. This includes any final binary64 multiplication error.

| Factors N | Degree attained in the fused experiment | Normal rows ruling out one degree less | Excluded error radius | Enclosed evaluation error¹ |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 10 | 11 | 2⁻⁴⁹ | < 8.45 × 10⁻¹⁶ |
| 2 | 8 | 10 | 2⁻⁴³ | < 5.52 × 10⁻¹⁶ |
| 4 | 7 | 10 | 2⁻⁴⁴ | < 4.95 × 10⁻¹⁶ |
| 8 | 6 | 10 | 2⁻⁴² | < 4.69 × 10⁻¹⁶ |
| 16 | 6 | 9 | 2⁻⁵¹ | < 4.57 × 10⁻¹⁶ |
| 32 | 5 | 9 | 2⁻⁴⁴ | < 4.51 × 10⁻¹⁶ |

¹ Under the standard evaluation assumptions below. The fourth column
rounds the actual obstruction down to a convenient power of two. For
$N=16$ the last column exceeds that convenient threshold. The check
compares *exactly* to the smallest of the three actual gaps, greater
than $5.06\times10^{-16}$ there. The error bound for floating evaluation
uses additional interpolation nodes.

### Obstruction for arbitrary real coefficients

Take an `exclude` row in [the witness list](../tests/kernels/expf/sites.txt).
The desired positive normal answer is $y_i$ and $h_i$ is +1 for
its upper rounding edge or −1 for its lower edge. Let $E_i$ be the
midpoint with that neighbor divided by $2^{n_i}$. Correct rounding
implies, even if we allow ties on either side,

$$
 h_i\big(P(r_i)-E_i/T_{j_i}\big) \le |e_i|.
$$

The reciprocals of the unknown scales enter **linearly**. The checker
constructs positive integer weights $w_i$ and checks both sets of
cancellations using exact arithmetic.

$$
 \sum_i w_i h_i r_i^a=0\quad (1\le a\le q), \qquad
 \sum_{i:j_i=j} w_i h_i E_i=0\quad(\text{every }j).
$$

Summing leaves $\max_i |e_i|\ge \sum_i w_i h_i/\sum_i w_i$.
Each reported strict lower bound follows by integer comparison. Missing
a scale equation could incorrectly exclude a feasible table. A fault
test changes a single edge while holding the polynomial moments fixed.

The answer words are themselves checked. For $t=|x|/256\le1/2$,
let $L=\sum_{a=0}^{20}t^a/a!$. The positive remaining terms
sum to at most $2t^{21}/21!$. Raise both rational endpoints to
the 256th power and use reversed reciprocals for negative $x$.
Both are strictly inside the requested cell. CI also checks these
answers using MPFR. No exponential library supplies a premise for the
rational certificate.

### Why floating evaluation cannot rescue a lower degree here

Assume finite binary64 coefficients, $c_0=1$, and exact positive
binary64 factors $2^nT_j$ on the witness and interpolation rows.
Compute the polynomial using Horner, Estrin or adjacent pairs starting
at $c_1,c_2$ followed by Horner in $r^2$ and a final multiply-add
with 1. Allow each multiply-add to fuse or split. Multiply by the
factor in binary64 and narrow. Rounding is nearest-even with gradual
underflow. The exact-residual variant is an abstract input to the
arithmetic graph. No overflow or nonfinite intermediate can lead to a
required finite normal answer through these arithmetic trees. This
last inference would fail with saturation, comparison-based repair
or a path discarding such a result.

Here is the argument for bounding even initially unbounded coefficient
magnitudes. For a smaller degree, pad missing high terms by zero.

1. For a subtree track a bound $x$ on the magnitude of its exact
   value and $e$ on its absolute evaluation error. For $xy+z$
   with error majorants $e,f,g$, take
   $U=(x+e)(y+f)+z+g$ and
   $D=(x+e)(y+f)-xy+g$. Allow the split product to add
   $\delta=2^{-53}(x+e)(y+f)+2^{-800}$ when the addend is
   nonzero or uncertain. Use $D+\delta+2^{-53}(U+\delta)+2^{-800}$
   as the error bound. For a pure multiply use $\delta=0$.
   The large absolute allowance covers binary64 underflow. The
   last product must be normal in binary64 on any correct witness.
   Its relative error bound still holds after dividing by the scale.
2. Write $a_i=c_i/2^i$, $B=\max_i |a_i|\ge1$. Bound the tree
   with $|c_i|\le2^i$ to obtain $\gamma$. At arbitrary $B$
   the bound is at most $\gamma B$. Each multiplication has at
   least one input independent of coefficients. All additive error
   allowances can also be multiplied by $B$.
3. Use zero and $q$ additional `node` inputs in cell $n=j=0$.
   Evaluation at zero is exactly 1 before scaling, so
   $|T_0-1|\le2^{-24}$. The other target words lie between 1/2
   and 2, with rounding radius at most $2^{-24}$. Thus
   $|Y/T_0-y|\le3/(2^{24}-1)<2^{-22}$ at these nodes.
4. Set $V_{ji}=(2r_j)^i$ and let $b=V^{-1}y$,
   $s_i=\sum_j|(V^{-1})_{ij}|$. Exact elimination verifies
   the inverse columns. We obtain
   $|a_i|\le|b_i|+s_i(2^{-22}+\gamma B)$.
   The maximum slope $\gamma\max_i s_i$ is strictly less than
   one. Solving this inequality for $B$ and substituting into
   each row gives individual coefficient bounds. Re-evaluating the
   error tree with those bounds gives the last column.

This proof by contradiction uses correct results on the interpolation
nodes as necessary conditions for an all-input implementation. It does
not assume good conditioning of a proposed polynomial. The bound is
independent of its fitted coefficients. It rules out whole lower degrees
under the stated restrictions, leaving open alternative reductions,
per-bin coefficients, a different evaluation graph or error corrections.

### Constructive side

The search used host binary64 `exp` only to rank promising distances
to binary32 midpoints. It took 1,300 close constraints, started from
a Chebyshev approximation of $(2^{r/N}-1)/r$ on [−1/2,1/2], and
solved a maximum common slack linear program in coefficient corrections.
We used the SciPy HiGHS dual simplex solver with the scaled basis
$(2r)^a$ and units of $2^{-48}$. The `exclude` systems also varied
reciprocal scales. The fitted kernels instead fix $T_j$ to the nearest
binary64 value to $2^{j/N}$.

Reconstruction needs neither SciPy nor that ranking. For a degree
$d$, the `fit` rows give $d+1$ equations
$h_i(P(r_i)-E_i/T_{j_i})=-s$ in the $d$ coefficients and common
slack $s$. The exact solution has $s>0$, and an independently
checked positive combination gives an upper bound of $s$ on
this *selected set*. Power-of-two roots and midpoint comparisons on
integers determine the table. Each emitted coefficient passes a strict
binary64 midpoint test. The full enumeration, separate from fitting,
establishes the observed result after rounding the coefficients and
operations. It also checks values far from all selected inputs.

In the eight-entry case a single 64-byte register holds the adjusted
scales. One permutation chooses the entry and adding the shifted
reduction integer to its bits also inserts the exponent. No table
gather, data-dependent repair or scalar detour is needed. The
one-factor version has no indexed scale table but still uses ten
coefficients, a reciprocal-log constant, bias and clamp constants.
Increasing the table to sixteen entries does not buy a lower degree in
this model. Replacing only the tuned $c_1$ by the nearest binary64
value to $\ln(2)/8$ changes the answer on `0x4039cb53` from
`0x4191d5c8` to `0x4191d5c9`.

## Measured throughput

The [plan](../benchmarks/exp-plan.md) was frozen at `a59be910`.
The timer and inputs were frozen at `521da14c`. We measured on
one pinned 9950X core, with a quiet sibling and no concurrent builds.
[Native objects](../benchmarks/exp-native.json) used `-O3 -march=znver5`.
Each compiler linked the same objects twice, reversing object order.
Every workload was repeated for seeds 11, 29 and 47. The shifted
Inkling 2 Mini inputs used fixed captured words. Other arrays were
seeded. Each configuration used 30 randomized paired blocks after
calibration and warmup. Identical outputs were required within each
comparison, including all six padded elements on the captured arrays.

The [replay script](../benchmarks/exp_evidence.py) reads four sets of
paired blocks from [Clang](../benchmarks/evidence/xp-clang.tar.gz),
[Clang with reversed link order](../benchmarks/evidence/xp-clang-alt.tar.gz),
[GCC](../benchmarks/evidence/xp-gcc.tar.gz) and
[GCC with reversed link order](../benchmarks/evidence/xp-gcc-alt.tar.gz).
Run `python3 -BO benchmarks/exp_evidence.py --show` to inspect the separate
medians, and `make expf-ledger` to check the word-comparison records.
The 4,096-input ranges require all four archives and all three seeds.

Below, ratios are baseline time divided by candidate time. Each range
spans the twelve separate paired medians. The last column spans the
endpoints of their individual 95% percentile intervals from 10,000
paired resamples. It is neither a pooled estimate nor a simultaneous
confidence interval. We also recomputed the medians with rational
ratios. As a secondary check, both primary comparisons had all 30
blocks favor the candidate in every configuration.

| Array and comparison | Baseline ns/value | Candidate ns/value | Paired ratio | Interval endpoints |
| --- | ---: | ---: | ---: | ---: |
| 4,096, glibc vector double narrowed vs `rn8x8` | 0.386–0.405 | 0.218–0.227 | 1.701–1.862 | 1.700–1.865 |
| 4,096, scalar glibc `expf` vs `fma8` | 1.138–1.147 | 0.216–0.218 | 5.242–5.271 | 5.232–5.279 |
| 4,096, CORE-MATH vs `rn8x8` | 1.199–1.642 | 0.214–0.225 | 5.322–7.675 | 5.314–7.683 |
| 4,096, earlier 16-lane project kernel vs `rn8x8` | 2.047–2.523 | 0.210–0.219 | 9.738–11.561 | 9.725–11.571 |
| 4,096, glibc vector double narrowed vs `rn4x2` | 0.500–0.519 | 0.489–0.511 | 0.980–1.057 | 0.978–1.066 |
| Shifted logits d0, vector double narrowed vs `rn8x8` | 0.386–0.391 | 0.216–0.225 | 1.724–1.810 | 1.720–1.814 |
| Shifted logits d1, vector double narrowed vs `rn8x8` | 0.385–0.390 | 0.216–0.225 | 1.723–1.800 | 1.719–1.803 |
| Shifted logits d0, scalar `expf` vs `fma8` | 1.131–1.141 | 0.217–0.219 | 5.189–5.227 | 5.181–5.231 |
| 40 MiB each way, vector double narrowed vs `rn8x8` | 0.391–0.397 | 0.241–0.249 | 1.577–1.644 | 1.573–1.645 |

The extra [control methods](../benchmarks/exp_controls.c) include
`_ZGVdN4v_exp` and `_ZGVeN8v_exp`, which widen exact binary32 inputs,
call vector double `exp`, then narrow to binary32. Both compositions
and the separate unmodified [CORE-MATH](https://core-math.gitlabpages.inria.fr/)
`cr_expf` passed the native all-word tests on both layouts of inputs
and both compilers. The trial used the [same compiled objects](../benchmarks/exp_build.py).
This empirical property need not hold for other vector math libraries.
GCC generated fused arithmetic for CORE-MATH and Clang kept separate
operations. CORE-MATH also addresses other rounding modes and the
earlier project kernel uses binary32 arithmetic only.

### Costs and regressions

On the compact array, replacing the sixteen-entry polynomial with the
eight-entry one gave ratios 0.995–1.013. Neither consistently won.
Dropping to four factors needed another degree and the eight-entry
kernel beat it by 1.061–1.100×. The table-free polynomial lost by
1.207–1.253×. The larger 32-entry design saved one degree but needed
more permutations and lost by 1.108–1.140×. These are comparisons
within one family, without a hardware counter attribution.

The four-lane candidate was slower than narrowed vector double in five
of twelve compact configurations. The relaxed glibc 16-lane binary32
kernel took 0.140–0.145 ns/value on this input. It is a faster option
when weaker accuracy is acceptable. The outputs differed from both
primary contracts so no speed ratio is assigned against them. See
[all comparisons and replay](running.md#binary32-exponential) for
the short, misaligned and stress arrays and the other controls.

These data concern repeated array calls. Buffers were ready in memory.
We did not charge for computing the maximum, shifting logits, padding
or loading a model. We did charge for reading every supplied word,
processing exceptional inputs and writing every result. The data do
not establish a speedup for inference or imply that this kernel ran
inside Inkling. The measured curves can guide a vector library choice
given a pinned scalar path or an explicit direct-rounding contract.
An optimizer must separately discharge the environment and symbol
resolution obligations.

## Related work and scope

[RLibm](https://www.cs.yale.edu/homes/lim-jay/publications/rlibm_POPL2021.pdf)
already formulates rounding intervals as linear constraints.
[RLibm-32](https://arxiv.org/abs/2104.04043) uses counterexamples and
piecewise approximation, and the [evaluation study](https://people.cs.rutgers.edu/~santosh.nagarakatte/papers/cgo-2023-rlibm.pdf)
investigates efficient evaluation orders.
[Sollya](https://sollya.org/sollya-4.0/help.php) has tools for degree
estimation under a uniform approximation norm.
[Anderson and colleagues](https://arxiv.org/abs/2605.15547) describe
correctly rounded SIMD libraries including single-precision exponential,
with small tables and permutes among their techniques. Their work
addresses additional rounding modes. We did not time
[SLEEF](https://sleef.org/) or any other vector library here.

The research question here is the exact trade between one common
polynomial and arbitrary positive factors for a particular discrete
reduction, including how far rounding can undermine an infeasibility
certificate. The kernels and explicit witnesses are reproducible
instances. We make no priority claim. The rational argument and code
checks do not constitute a formal proof of an exponential routine from
real analysis through machine code.
