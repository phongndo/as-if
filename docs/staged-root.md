# A rounded square root followed by a reciprocal

A compiler can remove a vector division while preserving both roundings
in `1.0f/sqrtf(x)`. On one Zen 5 host the [fixup kernel](#timing-and-limits)
ran about 1.24× as fast as native square root and division on hot
independent inputs. Streaming gained nothing and dependent chains lost.
The [LLVM pass](#late-llvm-lowering) also lost on a force kernel and
on subnormal inputs. A separate experiment replaced **both** operations
with a shared estimate. The first correction lost on hot arrays. A
different correction using a residual bias won on that workload.

Correcting a reciprocal estimate with fused multiply-adds is
[established](#prior-work-and-open-questions). This page adds one schedule
with an upward rounding, its sharp seed condition and an LLVM pass.

## Observable result

The target is `RN(1/RN(√x))`, where RN rounds to binary32, nearest with
ties to even. Replacing it by `RN(1/√x)` [changes the target](rsqrt-cr.md).
The standalone reciprocal target is `RN(1/x)`. Use gradual underflow, no
unmasked exceptions, no observability of status flags or errno and
exactly the indicated fused operations. Existing code that needs a
particular sequence of FP exceptions is outside this contract.

On x86 the [first implementation](../kernels/x86_64/up_inverse.h)
uses `VSQRTPS`, then `VRCP14PS` and four FMAs. Given a positive
denominator `y` and a reciprocal estimate `r` it computes

```text
d = RN(1 − y r)
g = RU(r + r d)
D = RN(1 − y g)
z = RN(g + g D)
```

Each line uses one fused multiply-add. RU rounds toward positive
infinity using the EVEX per-instruction control. The other operations take
their mode from MXCSR, which must select nearest rounding and gradual
underflow. Apply this directly to a positive
finite square root, including the root of the smallest positive
subnormal. `VFIXUPIMMPS` applied to the rounded root copies a quiet
NaN, maps signed zeros to the corresponding infinities and positive
infinity to positive zero. For a general reciprocal, use the absolute
value on `[2^-126,2^126)` and restore the sign. Fall back to native
division for a whole vector with a lane outside this interval. The
lower bound avoids subnormal arguments to the estimate. The upper
bound keeps both the exact result and first iterate on a normal grid.

## A sharp seed condition

Set `M = 2^24`, `u = 1/M`, `S = M²`. For this four-FMA schedule and
binary32 seeds, the largest **symmetric open** interval certified by the
[Lean proof](../AsIf/Optimizations/UpInverse.lean) is

```text
|yr − 1| < 4097 u − 4098 u².
```

The exact two-sided interval for the signed product error is slightly
larger on the negative side. Its endpoints are `−4097u+4096u²` and
`4097u−4098u²`. The denominator `3fffffff` and seeds `3efff000` and
`3f000801` fail at those respective endpoints. The proof checks that
the first iterate lies between 1/2 and its actual predecessor, including
the spacing change below 1/2, then rounds up to 1/2. The final FMA
rounds its exact midpoint down in both cases.

A relative error at most `2^-12` suffices. At the positive endpoint, `y = 3fffffff`
and `r = 3f000801` (hex words) give `3f000000` while the correctly
rounded reciprocal is `3f000001`. This is a counterexample to a wider
uniform guarantee. A particular estimate implementation may avoid it.
The [Intel specification](https://cdrdv2-public.intel.com/782156/325383-sdm-vol-2abcd.pdf#page=2156)
for VRCP14PS has a stronger accuracy target. The proof does not certify
any particular processor's estimate circuitry.

### What the proof checks

Normalize away reciprocal powers of two. Write `y = 2m/M` with
`M/2 ≤ m < M` and `r = t/(2M)`. A seed immediately below 1/2 is
possible. From 1/2 up, `t` is even. Powers are factored out before
applying the model. Near the large-denominator boundary even a
subnormal seed has this form since its grid after normalization is
a subset of the allowed grid. The nonzero product residuals are
multiples of `1/S` and stay normal. The output binade is `[1/2,1]`
at the normalized scale, including the carry.

* `Seed` encodes the bit constraint and open bound. Write `e = mt−S`.
  `round24` computes the first residual in units `1/S`, using the
  bit length and an integer nearest-even division. The bound
  `|Sd + e| ≤ |e|/M` follows from the cut rule for that rounding.
* Put `a = |e|`. Multiplying the unrounded first update by `y` and
  scaling the product error by `S²` gives
  `−e² + (S+e)(Sd+e)`. This lies between `−a²−2Ma` and `S`, using
  `−a²+2Ma ≤ M²`. At `m=M−1`, a sharper lower bound follows by
  treating the last allowed seed below 1/2 (`3efff001`) with its actual
  rounded residual. This is where the spacing of the seed matters.
* Let `G = Mg` and `A = 2Gm`. `asymmetric` proves
  `A−S ≤ 2m` and `S−A < M` or, away from `m=M−1`,
  `S−A ≤ 5M/4`. `normalized` proves `M/2 < G ≤ M` for the upward
  ceiling calculation. At a power of two the first residual is exact.
* `second_exact` uses the parity and magnitude of `A−S`. Its absolute
  value is even and below `2M`, so the second residual is representable.
  `last_input` proves that the last FMA input lies in `(1/2,1]` and
  that its significand before rounding is
  `(S²−(A−S)²)/(2mS)`. Compare this with the ideal `S/(2m)`.
* For any midpoint, let `B = (2i+1)m`. Equality `B=S` is impossible
  because the odd factor of a power of two would have to be one and
  `m<S`. The correction can only move the ideal value down. If `B<S`,
  it suffices that `(A−S)² < (S−B)S`. This holds for `|A−S|<M`.
  For an overshoot of at least `M`, `A−B` is an odd multiple of `m`
  greater than `m`. Hence `S−B ≥ m ≥ 4`. On the low side with
  `S−A ≥ M`, a gap `S−B=1` would force `B−A=m`, then `m=M−1`,
  excluded here. A gap of two suffices since `(5/4)² < 2`.
* `correct` equates the algorithm and the exact nearest-even
  significand. `sharp` evaluates both failing seeds. Both are in
  the [axiom audit](../tests/Audit.lean). Converting physical operands
  into these normalized integers, IEEE instruction behavior, NaN
  handling, emitted bytes, loads and stores are separate obligations.

Rounding the first update to nearest instead fails even for
`y=3fffffff` and `r=3f000000`. Its first result is exactly 1/2,
so the final FMA lands on a midpoint and rounds down. The ideal
reciprocal is just above it. Repeating that nearest update from the
same rounded value cannot escape the tie.

## Can one estimate replace both instructions?

A [second kernel](../kernels/x86_64/staged_root.h) starts with a
reciprocal square root estimate. Every lane must satisfy
`2^-102 ≤ x < +∞`. One rejected lane sends the entire vector to
native square root and division. Assume
`|r√x−1| ≤ 2^-14`. All operations below round once to nearest,
including each parenthesized FMA.

```text
s = RN(x r)
d = RN(1/2 − (r/2) s)
t = RN(s + s d)
g = RN(r + r d)
y = RN(t + (g/2) RN(x − t t))
D = RN(1 − g y)
z = RN(g + g D)
```

Here `y` is the rounded root. The uncorrected `z` can be one unit
low. In particular `x=407fffff, r=3f000000` yields `z=3f000000`
instead of `3f000001`. Two alternatives work.

1. Form `ρ = RN(1 − y z)`. For normalized `y∈[1,2)` increment
   `z` one representable step if `ρ > y/(2M)`. Compute the threshold
   by retaining the root fraction field and setting the exponent
   to −25. Compare the signed bit patterns with a positive threshold.
2. Replace the last line by `RN(g + g RN(D+B))`.
   The **exact set of finite binary32 biases** that work for every
   permitted seed and input is `u² < B < 1.5 u²`. The [implementation](../kernels/x86_64/up_inverse.h)
   picks `1.25 u²`. This step costs one add and removes the second
   residual, integer comparison and masked increment.

The argument below is a numerical derivation with an integer case
check. The Lean theorem for the other kernel cannot be transferred
by changing the estimate. In particular `g` here estimates the inverse
of the real root and shares a rounded intermediate with `t`.

### Why the case check is finite

Normalize `x=X·4^k` with `X∈[1,4)`, `−51 ≤ k ≤ 63`. Scale `s,t,y`
like the root and `r,g` inversely. The fused residual `X−t²` needs
care near underflow. For normalized `t≥1` the difference is a multiple
of `2^-46`. After scaling this is a multiple of at least `2^-148`, so
any subnormal residual is exact. For `t<1` its magnitude exceeds `u`.
The other nonzero residuals and half scalings stay normal. A fused
square followed by subtraction has no intermediate rounding or
overflow of the square alone. Thus the normalized computation suffices.

Write `q=√X`, `r=(1+e)/q`, `s=q(1+e)(1+a)`,
`d=H(1+b)`, with `|a|,|b|≤u`, `|e|≤2^-14`. Direct expansion gives

```text
H = −e − e²/2 − a(1+e)²/2
(1+e)(1+d)−1 = −e²(3+e)/2 − a(1+e)³/2 + (1+e)Hb .
```

Bounding terms separately gives less than `0.595u` in magnitude.
Including final roundings gives `|j|<1.6u` for `j=gq−1` and
`|p|<2.6u` for `p=t/q−1`. With `|f|≤u` the relative error of the
root before rounding is

```text
−jp − (1+j)p²/2 − (1+j)(p+p²/2)f .
```

Its magnitude is below `11u²`, so the square differs from `X` by
less than `89u²`. With the correctly rounded root, `h=gy−1` has
magnitude below `2.61u`. The reciprocal pre-round product error is
`−h²−h(1+h)f` for another `|f|≤u`. This is smaller than `10u²` in
magnitude. Even allowing a bias up to `1.5u²` and another rounding of
the residual gives less than `16u²` by the triangle inequality.

For the first correction the positive error is at most
`u²/(4(1−u))` by completing the square. Every nonzero distance from
`y` times a reciprocal midpoint to one is at least `u²`. Consequently
the uncorrected result cannot be high. It is in `[1/2,1]` and at most
one step low. The exact residual has magnitude at most `u+10u²` and
is a multiple of `2u²`, hence representable. Testing the next midpoint
then gives exactly the increment rule above.

For the biased method set `N=M/2`, `X=w/N`, `y=m/N`. The
[integer checker](../tests/cross/staged_grid.py) uses the conservative
cutoff 128 for both kinds of midpoint proximity.

| Decision | Scaled distance to check | Enumeration |
| --- | --- | --- |
| Square root | `abs(4Nw − (2n+1)²)` | For every midpoint, check the nearest `w` and enforce the upper-binade spacing |
| Reciprocal | `abs(m(2n+1) − S)` | For every root, invert both root midpoint inequalities to recover possible `w` |

Outside these cuts the error bounds suffice. Inside, integer square
roots bound the interval of seeds and binary32 spacing selects all
admissible words. Rounding and FMA use integer arithmetic and check
each rescaling for exactness. The checker found 51 root inputs and
250 reciprocal inputs, with 298 in their union. Of 452,003 input
and seed pairs, 3,932 fail without correction. Both corrections pass.
For the bias, test the smallest and largest words strictly inside the
interval. The result is monotone in the added bias for each fixed
positive `g`. At `B=u²` the input and seed `407fffff, 3f000000`
fail low. At `B=1.5u²` the pair `40118223, 3f29c4fa` fails high.
Monotonicity excludes both closed outer regions. This necessity
statement concerns all admissible seeds. A single hardware table
can have a wider working interval.

## Physical checks

`make staged-grid` replays the integer cases here and in the
[three-FMA study](#finite-test-for-the-cubic-update). These checks rely
on the preceding error arguments to exclude inputs outside the chosen
cuts. `make staged-full` instead tests the compiled x86 kernels with the
estimates actually returned by the processor.

On a Ryzen 9 9950X, Clang 23.1.5, `-O3 -mavx512f -fno-fast-math
-ffp-contract=off -fno-lto`, the [sweep](../tests/cross/staged_root.c)
at `9b72d6ee` compared all 2³² words with [separately compiled
hardware operations](../tests/cross/staged_baseline.c). No result
bits differed for the checked reciprocal, square root with reciprocal
and fixup, shared estimate with increment or shared estimate with bias.
This includes NaN output words on this CPU. The ordinary nearest first
update missed 252 positive reciprocal cases. The uncorrected shared
estimate missed 230 cases over all exponents on its fast path.

This sweep uses contiguous input words. A separate control places
`−0` among fifteen copies of `407fffff`, moving it through all lane
positions to challenge the whole-vector fallback. That control calls
the increment variant. It leaves mixed-lane fallback for the biased
variant untested.

A [second sweep](../tests/cross/up_inverse.c) used an affine permutation
with odd multiplier to mix signs and exponents in each vector. The
checked reciprocal and fixup results again matched on all words. These
two layouts leave other lane combinations untested. For the forced
estimates at `3fffffff`, the smallest absolute product error causing
failure among 12,288 consecutive seeds was exactly `0x1.000ffeffep-12`,
at the word from `sharp`. This test interposes at the seed input,
bypassing the hardware estimate.

## Timing and limits

The [first record](../benchmarks/evidence/staged-root.tar.gz)
contains the shared increment comparison, named `checked`. The
[second record](../benchmarks/evidence/staged-inverse.tar.gz)
contains the shared bias and the separate root-with-fixup comparisons.
In particular the 1.240–1.333× range comes from `native` versus `fixup`
in that second record. See the [plans](../benchmarks/staged-plan.md)
and [replay](../benchmarks/staged_evidence.py). Same CPU, pinned logical
CPU 14 with sibling 30, Clang 23.1.5, `-O3 -march=znver5
-mprefer-vector-width=512 -fno-fast-math -ffp-contract=off
-fno-math-errno -fno-lto`. The first run used `a1af1357` and the
follow-up `3792a9d4`. The unit is a scalar input or one 3D vector.
The columns give the range of six paired median speed ratios and the outer
limits of their separate bootstrap intervals. Those limits have no joint
coverage.

| Workload | Baseline → candidate | Speed ratio | Range of per-cell intervals |
| --- | --- | ---: | ---: |
| Hot 4,096 | native → shared increment | 0.893–0.991 | 0.890–1.018 |
| Hot 4,096 | native → shared bias | 1.269–1.370 | 1.266–1.438 |
| Hot 4,096 | native → root with fixup | 1.240–1.333 | 1.235–1.387 |
| Hot 4,096 | Clang source → root with fixup | 1.244–1.316 | 1.235–1.389 |
| Hot 4,096 | native → omit fixup when legal | 1.306–1.423 | 1.300–1.483 |
| Short 16 | native → root with fixup | 0.999–1.001 | 0.999–1.003 |
| Tail 259 | native → root with fixup | 1.175–1.313 | 1.170–1.335 |
| Mixed zeros | native → root with fixup | 1.250–1.392 | 1.238–1.410 |
| Dependent chain | native → root with fixup | 0.655–0.656 | 0.654–0.658 |
| 3D normalization | native → root with fixup | 0.916–0.963 | 0.859–1.016 |
| 3D normalization | native → omit fixup when legal | 1.112–1.134 | 1.108–1.140 |
| 3D normalization | native → alternate native and fixup | 1.053–1.097 | 1.049–1.101 |
| Stream 2²⁴ | native → root with fixup | 0.990–0.998 | 0.983–1.004 |
| Signed reciprocal | native → guarded estimate | 0.761–0.763 | 0.759–0.764 |
| Signed reciprocal | native → alternate native and guarded | 1.242–1.247 | 1.230–1.251 |

Omitting the fixup requires a finite strictly positive input. In
normalization this includes the actual rounded squared length after
all additions and products. Finite components alone cannot guarantee
that range.

The follow-up primary comparison on hot inputs took 0.0659–0.0665
ns per element versus 0.0818–0.0883 for native. The candidate time is
steady and the upper ratios come from slow baseline cells, so 1.24× is the
safer figure. The first shared estimate lost even without the range check.
For signed reciprocal
the guarded update alone took 0.0392–0.0395 ns versus 0.0299–0.0300
for native. Alternating independent vectors brought it to 0.0243
ns. The timings do not identify execution ports. The assembly contains `VSQRTPS`,
`VRCP14PS`, a `{ru-sae}` FMA and `VFIXUPIMMPS` in the fixup path
and both `VDIVPS` and estimate code in the alternating path.
Loads and stores are unchanged. In the dependent chain the long
sequence of FMAs is costly. An automatic rewrite needs a cost model for
loop width, parallelism, memory traffic, neighboring operations and CPU.

## Prior work and open questions

Fused residuals, Newton corrections and their critical cases are known.

* [Harrison's account of Markstein's theorem](https://www.cl.cam.ac.uk/~jrh13/slides/sri-13jan00/slides.pdf)
  starts from an estimate within one ulp. Two nearest FMAs then give the
  correctly rounded reciprocal, except possibly when the significand of the
  denominator is all ones. The denominator `3fffffff` above is that classic
  exception. The same slides trade a looser error bound for a list of
  special cases.
* See also [Karp and Markstein](https://cr.yp.to/bib/1997/karp.pdf),
  [Harrison on formal division proofs](https://www.cl.cam.ac.uk/~jrh13/papers/hol00.pdf),
  [Theorem 6 on reciprocal midpoints](https://perso.ens-lyon.fr/jean-michel.muller/ASAP2010-a.pdf)
  and [Harrison's critical-case analysis](https://www.cl.cam.ac.uk/~jrh13/papers/arith16.html).
* [Dutton et al.](https://arxiv.org/pdf/2404.00387) use residual comparisons
  to correct estimates, including reciprocals.
* [Borges](https://arxiv.org/abs/2112.14321) studies a Newton step for the
  reciprocal square root, a different target from the two roundings here.

Once a correctly rounded reciprocal exists, preserving `RN(1/RN(√x))` is
immediate. A search did not find the upward rounding as a repair for the
exceptional denominator, the bound `4097u − 4098u²`, or the bias interval
`(u², 1.5u²)`. The division algorithms of Cornea, Harrison and Tang and of
Brisebarre and Muller were not opened. Priority is unresolved.

## Late LLVM lowering

The experimental [pass](../llvm/UpInverse.h) `as-if-up-inverse` matches ordinary `fdiv` of a vector of ones by
`llvm.sqrt.v16f32` after vectorization. It leaves the original root
available for other uses and introduces one stable choice of the
denominator before duplicating it. It requires x86-64, positive
AVX-512F and FMA features, the ordinary binary32 denormal environment
and a function permitting hardware FP. It declines fast flags,
strict FP, constrained intrinsics, accuracy metadata, operand bundles
on the root and calls to libm. Rewriting a library call could change errno
or binding behavior. No pass runs by default.

The pass raises `min-legal-vector-width` to 512 on a function it changes.
Without this, `llc` [aborted](compiler-audit.md#512-bit-vectors-that-the-target-splits)
for x86-64-v4 and four Intel targets that prefer 256-bit vectors. The
rewrite is timed on Zen 5 only. Its effect on those targets, including any
wider vectors elsewhere in the function, is unmeasured. A related
[software FP failure](compiler-audit.md#software-floating-point-target-selection)
is also fixed.

The [IR checks](../tests/llvm/up_inverse.py) cover both selection and
a concrete operation sequence with deliberately changed intermediates
and immediates. The [executable check](../tests/llvm/up_inverse.c)
compared the map from stock LLVM, GCC and the late lowering with
separate native instructions on every binary32 word in a permuted
layout. The outputs matched on z, including NaN words. This host
observation exceeds what [LLVM's rules for floating-point
operations](https://llvm.org/docs/LangRef.html#behavior-of-floating-point-operations)
promise for NaNs in general. A mutated nearest first update missed at
`407fffff`. Other kernels passed tests for 0–259 sites and varying
pointer offsets. Instruction bytes, vector tails and these compiler
interactions are outside the normalized Lean model.

Use `make up-inverse-full` for the all-word map comparison.
`make up-inverse-native` selects a sample of 2²¹ map inputs. Both
targets use selected controls for the other loop shapes.

The [third trial](../benchmarks/staged-plan.md#third-x86-test-with-automatic-llvm-lowering)
at `2e7ed29b` uses [ordinary source](../experiments/root/reciprocal.c), without
forcing AVX-512 width or unrolling. Stock optimized IR lowered with
`llc` had the same text bytes as direct Clang here. The 16-lane loop
changed in map, normalization and force. The smaller epilogues and
scalar dependence control retained native division. GCC 16.2.0 also
emitted a 16-lane map. The [records](../benchmarks/evidence/staged-late.tar.gz)
include the pass and object identities. Each cell gives the range of
paired median ratios, then the range of per-cell intervals. Hot times fell
from 0.0849–0.0960 to 0.0667–0.0693 ns per element against Clang.

| Workload | Clang / late | GCC / late |
| --- | ---: | ---: |
| 4,096 hot | 1.246–1.384 (1.229–1.403) | 1.238–1.281 (1.230–1.337) |
| Hot with one-float offset | 1.282–1.377 (1.242–1.400) | 1.244–1.324 (1.231–1.389) |
| Short 16 | 0.889–0.999 (0.888–1.001) | 0.801–1.001 (0.800–1.002) |
| Tail 259 | 1.183–1.304 (1.173–1.340) | 1.178–1.311 (1.173–1.345) |
| Wide | 1.270–1.326 (1.240–1.389) | 1.228–1.316 (1.224–1.359) |
| Positive subnormals | 0.840–0.851 (0.838–0.861) | 0.844–0.859 (0.836–0.864) |
| Stream | 0.996–1.002 (0.986–1.008) | 0.994–0.999 (0.990–1.003) |
| Scalar chain | 0.999–1.003 (0.996–1.004) | 0.999–1.001 (0.996–1.004) |
| Normalization | 0.934–0.972 (0.867–1.015) | 1.019–1.023 (1.018–1.026) |
| Softened pair force | 0.843–0.854 (0.832–0.899) | 0.838–0.846 (0.832–0.848) |

A [second session](retime.md) gave 1.232–1.307× against Clang on hot arrays.
The [repeat archive](../benchmarks/evidence/retime-staged-late.tar.gz)
and the first session both show losses on the force kernel. Compare
them with `python3 -B benchmarks/retime.py --show`. Against an
unrolled native control the original hot ratio was 1.239–1.336×.
The Clang normalization series drifts within the run. Its ratio
climbs from 0.84–0.86 in the first ten blocks to 1.02–1.03 in the last ten,
so its median depends on stopping at 30 blocks. The force experiment
measures a contribution before reduction, without integration or spatial
search. These tests do not justify a target-wide rewrite or an inference
throughput claim.

## Removing subnormal inputs to square root

For a positive binary32 subnormal with raw word `w`, write
`x = w·2^-149`. Converting the signed integer `2w` to binary32 is
exact and gives `x·2^150`. Its rounded square root is the rounded
root of `x` scaled by `2^75`. In a stand-alone square root, subtract
75 from the exponent. When dividing one by that root, use numerator
`2^75` instead of undoing the shift. There is also an exact lift by
`2^126`. Set the exponent field to 127 and subtract one. This time
the numerator becomes `2^63`. Both methods avoid *any* subnormal
FP operand on these lanes.

[Lean](../AsIf/Optimizations/LiftRoot.lean) proves scale transport by
shifting the comparisons that define rounding. It proves both concrete
identities including integer conversion or floating subtraction, square
root and division under the project's binary32 nearest-even model.
There is no assumption that the scaled root is normal. This follows
in the proof. The [AVX-512 code](../kernels/x86_64/lift_root.h)
uses an unsigned comparison of `w−1` with `0x007fffff`. Thus zero,
negative values and NaNs bypass the lift. One arm combines conversion
with the upward reciprocal and restores the power of two afterwards.
The proof does not cover vector masks or that combination end to end.

On z the [test](../tests/cross/lift_root.c) (`make lift-full`) compared every binary32
word after an affine permutation and every positive subnormal in all
16 lane positions against the original instructions. All output words
matched. The converted square-root loop used two packed integer adds,
an unsigned compare, masked `VCVTDQ2PS`, `VSQRTPS` and an exponent
adjustment. [Fourth trial](../benchmarks/staged-plan.md#fourth-x86-test-with-subnormal-inputs)
at `d9628471`, [data](../benchmarks/evidence/staged-lift.tar.gz).
Ratios have the same convention as above. The first result column
returns only the rounded root. The other two preserve both roundings and
include the reciprocal. In particular, the 2.419–2.423× range on
all-subnormal inputs measures conversion for square root alone. For
the staged expression with native division the corresponding range
is 2.249–2.275×.

| Input on 4,096 hot lanes | Native sqrt / converted | Native pair / converted pair | Native pair / combined |
| --- | ---: | ---: | ---: |
| Normal | 0.998–1.002 (0.996–1.005) | 0.880–0.997 (0.878–1.010) | 1.141–1.230 (1.132–1.282) |
| 2 or 3 tiny | 1.183–1.551 (1.180–1.554) | 1.202–1.338 (1.201–1.459) | 1.554–1.688 (1.552–1.690) |
| 256 tiny, clustered | 1.174–1.179 (1.172–1.182) | 1.101–1.185 (1.096–1.239) | 1.423–1.427 (1.420–1.430) |
| 244–264 tiny, scattered | 2.399–2.422 (2.394–2.428) | 2.223–2.240 (2.216–2.452) | 2.879–2.889 (2.871–2.895) |
| All tiny | 2.419–2.423 (2.412–2.428) | 2.249–2.275 (2.241–2.486) | 2.906–2.934 (2.901–2.941) |

The clustered inputs affected 16 of 256 vectors, versus 161–173
for scattered inputs. These are fixed arrays used repeatedly. They
do not isolate a cost per affected vector. The sparse effect needs
testing on changing data and longer streams. On all tiny lanes using
subtraction gave 2.247–2.269× for the native pair. Simply multiplying
by `2^126`, still operating on tiny FP inputs, gave 1.195–1.205×.
The combined version cost throughput on normal data compared to
fixup without conversion (0.913–0.917×).

A separate change kept the reciprocal estimate for special inputs
using masked updates. Compared to fixup this gave 1.048–1.054× on
normal inputs and 1.046–1.052× on mixed zeros. The normalization
loop still lost to native at 0.915–0.970×. All comparisons use
gradual underflow, with status and traps outside the contract.

## A reciprocal with three FMAs

With a sufficiently accurate estimate, two upward roundings let
the final FMA do the only nearest rounding after the estimate.
Keep the normalization, grids and observables above and compute

```text
d = RU(1 − y r)
t = RU(d + d²)
z = RN(r + r t)
```

This is a truncated geometric series. In exact arithmetic the
product error `h = yr − 1` becomes `h³`. The question is whether a
particular rounding schedule keeps that change on the right side
of every binary32 midpoint. For this schedule the sharp open interval
around zero covering all binary32 estimates is

```text
−37945922 / S < h < 37945924 / S.
```

Both endpoints fail high. At `y=3fc100c1`, estimates `3f29c79f`
and `3f29c7a2` return `3f29c7a1` in place of `3f29c7a0`.
[Integer check](../tests/cross/cubic_grid.py). This permits `2u`
relative error. It can use a full-accuracy approximate reciprocal
like the [PTX instruction](https://docs.nvidia.com/cuda/parallel-thread-execution/index.html#floating-point-instructions-rcp),
with its one-ULP specification, when the input and estimate stay
on the normal grid. It cannot use the `2^-14` estimate guarantee
in the first experiment.

[Kahan's lecture notes](https://people.eecs.berkeley.edu/~wkahan/CS279/recip.pdf#page=1)
already give the third-order iteration, a rearrangement using the
residual and a historical machine comparison. The mathematical
iteration is known. Priority for this directed rounding schedule,
the sharp binary32 bound and its use after the rounded root is
unresolved.

### Finite test for the cubic update

Write `d = −h+a` and `t = d+d²+b`. The relative error of the
unrounded final FMA is

```text
h³ + (1+h) [a(1−2h+a)+b].
```

In both applications below `|h| < 3.21u`. Upward rounding on a normal
binary32 grid has relative error at most `2u`. Thus `0 ≤ a ≤ 6.42u²`
and `0 ≤ b < 6.43u²`. All nonzero residuals remain normal. In
particular `h` is an integer multiple of `1/S`, and `d+d²` does not
cancel severely. The displayed error is smaller than `13u²` in
magnitude. For `y=m/N` a reciprocal midpoint is `(2n+1)/(2M)`.
The product gap in units of `1/S` is `|m(2n+1)−S|`. An exact tie
is impossible. A binade crossing at 1 is harmless because for `y=1`
the error stays well inside both rounding cuts. Away from the two
endpoints of the binade the uniform grid applies. At `m=M−1`
the lower midpoint is still above 1/2.

The [checker](../tests/cross/cubic_grid.py) takes both neighbors of the reference for each `m` and
retains gaps up to 32. On those 64 denominators it enumerates all
197 estimate pairs in the **closed** interval. It chooses the enclosing
grid by integer ceiling and floor of `(S+hS)/m` at the endpoints,
then filters for representable values. Only the two endpoint pairs
fail. Together with the bound outside those cuts this establishes
sharpness for a uniform estimate hypothesis. The finite check cannot
show whether any particular processor returns either failing seed.

### Can the square root share the estimate?

For `2^-102 ≤ x < +∞` and the same scaling argument as before,
take a binary32 `r` with `|r√x−1| ≤ 2.2u`. This includes the
[PTX approximate reciprocal square root bound](https://docs.nvidia.com/cuda/parallel-thread-execution/index.html#floating-point-instructions-rsqrt).
For `y = RN(√x)` we have `|yr−1| < 3.21u`. The standalone interval
alone is insufficient, but `r` and `y` now depend on the same `x`.
The checker inverts the root midpoint comparisons, bounds the
permitted `r` by squaring both endpoints, and checks each seed
at every critical input. The cubic result with **correct** `y`
passes all 926 pairs. Switching just the first upward FMA to nearest
fails once. Changing just the second fails four times.

A known short square-root correction, also described by
[Juffa](https://forums.developer.nvidia.com/t/performance-tweak-for-single-precision-square-root/173274),
uses `s=RN(xr)` followed by `RN(s+(r/2) RN(x−s²))` with two FMAs.
In the root error formula above substitute `|j|≤2.2u` and
`|p|<3.201u`. The relative error before rounding is below `15.5u²`
and the normalized squared gap is below `125u²`. The original cutoff
128 therefore suffices. There are exactly three failures for this
seed bound, all one step low. Hex words below are normalized.

| Input | Estimate | Correct root | Short correction |
| --- | --- | --- | --- |
| 3fa97bef | 3f5e797e | 3f9349ea | 3f9349e9 |
| 3ffc114a | 3f366d09 | 3fb39fa6 | 3fb39fa5 |
| 406e9372 | 3f049780 | 3ff7226d | 3ff7226c |

Checking these normalized input words before using the short form
suffices. A particular GPU can also avoid all three bad estimates.
This is a numerical argument with an integer check, separate from
the Lean proof for the four-FMA algorithm and from measurements.

### When a wrong root can be left alone

For the tighter bound `|r√x−1| ≤ 2.15u`, the first bad pair is
excluded. Of 906 remaining critical pairs, two give a wrong root
and only one gives a wrong **final** word. The last row above
returns `3f04977f` with either root. At normalized input `3ffc114a`
the permitted seed words end in `07`, `08` and `09`. The results
are `3f366d07`, `3f366d07` and `3f366d08`, respectively. The first
is correct in all three cases. Thus at this one input we can preserve
odd answers and decrement even ones. Keep the low 24 input bits to
retain exponent parity. Scaling the answer by a power of two leaves
the test on its last bit unchanged. [CUDA version](../kernels/cuda/cubic.cuh).
It cannot supply a separately observable square root.

The `2.15u` bound includes `2^-22.9` since `2·40^10 < 43^10`. The
standalone reciprocal argument needs error against the **exact**
value. A distance of at most one word from a rounded reference
would allow the failing lower endpoint. Instruction accuracy is a
precondition and must be checked independently when in doubt.

### Sharing the estimate on a physical T4

The [preregistered pilot](../benchmarks/cuda-root-plan.md) used a Tesla
T4, 40 SMs, driver 580.82.07 and CUDA 13.0.88. The [device program](../tests/colab/cubic.cu)
at `bbcf04ef` assigned one thread per binary32 word in 256 contiguous
launches. The [device log](../benchmarks/evidence/cubic/t4.txt)
records 2³² threads, 1,929,379,840 inputs
on the common path and 345 matching one of the three guards. There
were zero reported seed failures. The binary64 test on `|xr²−1|`
uses a strict cutoff of `4.29999u`. The first product is exact and
the rounding uncertainty on the second product near one is at most
`2^-53`, much smaller than the slack to `4.30u−(2.15u)²`.

The variants matched the device's nearest-even square root followed
by division of one for every input word, including off-range fallbacks.
The short root agreed on every common input on this GPU. The standalone
reciprocal variants agreed with device division too. These are
**exhaustive comparisons to the same device and compiler**. They
share intrinsics and exceptional paths and ignore FP status. Forced
bad seeds reproduced the integer predictions. Keeping the device's
rounded root and switching the two upward corrections to nearest
produced 230 wrong words, starting at `0d7ffffe`.

Ratios below divide CUDA event time for ordinary source by time for
the candidate. Entries are the range of the three **separate** medians
over 30 shuffled paired blocks for each seed. The [reader](../benchmarks/cubic.py)
replays the [timings](../benchmarks/evidence/cubic/asif-cubic-times.00)
in `make evidence-math`. It also reports the outer limits of the separate
95% bootstrap intervals.
These shared-device observations do not measure run-to-run variation
across allocations.

| Work per thread or workload | Explicit intrinsic | Three guards | Short | Final output alone |
| --- | ---: | ---: | ---: | ---: |
| Four feedback chains | 0.9999–1.0005 | 0.9103–0.9118 | 1.3405–1.3419 | 1.2019–1.2064 |
| One feedback chain | 0.9994–0.9999 | 0.9216–0.9234 | 1.3108–1.3145 | 1.1179–1.1199 |
| Normal map | 0.9998–1.0010 | 0.9999–1.0001 | 0.9989–1.0006 | 0.9994–0.9999 |
| Mixed map | 0.9992–1.0000 | 0.9994–0.9999 | 0.9986–1.0000 | 0.9993–0.9995 |
| Normalize 3 components | 1.0001–1.0007 | 0.9993–1.0000 | 0.9984–1.0004 | 0.9989–1.0009 |

The primary comparison, with three guards, **regressed**. The three-guard interval limits
were 0.9086–0.9123. Dropping the guards entirely depends on the actual
estimate table. The final-output rule needs just the error bound above.
The three four-chain seed medians went from 0.2496–0.2535 to 0.2068–0.2133 ms
(interval limits 1.2001–1.2104). Neither improved the memory-intensive cases. Standalone signed
reciprocal reached 0.8891–0.8899 for the guarded cubic and
0.9977–1.0017 for the intrinsic against ordinary division.

In the [saved disassembly](../benchmarks/evidence/cubic/asif-cubic-code.00), the source
and explicit four-chain instruction sequences coincide. Each normal
iteration uses `MUFU.RSQ`, two `FMUL.FTZ` and two `FFMA` for the root,
then a separate `MUFU.RCP`, two more `FFMA` and an `FADD.FTZ` with
checks. The final-output fast path has just one estimate, two multiplies,
two root FMAs, two `FFMA.RP`, one nearest FMA and integer checks and
correction. The fallback still has both estimates. Neither instruction
counts nor a register loop whose inputs can converge to one predict a
whole-application win. A compiler would need a target-specific cost
model and to establish that no other use observes the intermediate root.
