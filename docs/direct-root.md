# Rounding a reciprocal square root once

The target is the binary32 word nearest to the real number `1/√x`
for every positive finite binary32 x. This includes subnormal
inputs. For example, the direct answer at `3f800001` is `3f7fffff`.
Using a binary32 square root first would give `3f800000`. These
[contracts differ at 556,013,448 inputs](rsqrt-cr.md).
[Preserving that intermediate rounding](staged-root.md) requires
a separate transformation.

There are two kinds of result. One is a proof that binary64 arithmetic followed
by a single narrowing is correct for every input. The other is a set of short
binary32 corrections. Some work for **any** estimate within an error bound.
Others need a check of the particular estimate function.

* On Zen 5 the [16-lane kernel without exponent reduction](#cpu-performance-across-workloads)
  reached 0.939–0.952× the speed of the reduced kernel on a hot map.
  Against the weaker serial widening baseline it reached 4.428–4.490×
  on a hot map and 1.267–1.273× on a stream. The streamed comparison
  against the reduced kernel is missing.
* On a Tesla T4 the [normal-only upward variant](#tiled-force-calculation)
  reached 1.244× the CUDA intrinsic’s speed in one tiled force test.
  An earlier streaming map gained nothing.

Throughout, U is 2⁻²⁴. RN is nearest-even with gradual underflow.
RU rounds toward positive infinity. Inside one rounding, a product
plus an addend is fused. Every listed rounding matters. Only the
result word is observable. Exclude trapping, status flags, errno,
directed modes other than the indicated RU, and reassociation.
For a seed radius b in units of U, require positive finite g with
`|g√x − 1| ≤ bU`. The proofs use the equivalent two rational
comparisons on `x g²` for `0 ≤ bU ≤ 1`. They do not assume that g is
correctly rounded.

## Where a wider calculation is safe

A single binary32 rounding after **two** binary64 operations works
on this entire domain. Specifically, widen x exactly, use binary64
RN for square root and for division of 1 by its result, then narrow
once. This gives a convenient source expression to recognize in
compiler IR, and a useful independent reference. Simply counting
significand bits would leave possible midpoint crossings unresolved.

Write `x = 4^k A/2^23` and normalize the reciprocal square root to
[1/2,1]. The midpoints within this interval are `m = (2j+1)/2^25`.
At a cut the absolute squared residual is

`|A (2j+1)² − 2^73| / 2^73`.

* [WideRoot](../AsIf/Optimizations/WideRoot.lean) finds a unique
  minimizing reduced pair, `A = 24392134`, `j = 9838750`. The
  minimum is `5034742 / 2^73`. Uniqueness refers to reduced
  coordinates. Scaling the input by powers of four can replicate
  a cut. No midpoint is an exact answer.
* [WideIEEE.bounds](../AsIf/Optimizations/WideIEEE.lean) proves
  `|x y² − 1| < 4194305 / 2^73` for the actual rounded binary64
  quotient y, including the rounding of its denominator. The
  matching bounds on both adjacent cuts survive the original
  exponent. Hence no answer crosses a cut or lands on one.
* [The 41-byte leaf](../kernels/x86_64/wide_root.S) implements this
  calculation for eight input lanes.
  [WideRootLeaf.run](../AsIf/Optimizations/WideX86.lean) connects
  the specified bytes through a local decoder and machine model
  to each positive finite lane, with the stack permission assumed
  by the return instruction. This includes the model's return
  obligations, unchanged memory and cleared upper half. It trusts
  the instruction model and [assumes the usual MXCSR](#mxcsr-assumption).
  [A separate test](../tests/kernels/wide_root.cpp)
  checks linked and mapped text, calls the leaf and tests numerical
  results. At `1a16cd49` on a Ryzen 9 9950X the full run agreed
  on all 2,139,095,039 positive finite inputs. That run does not
  validate every combination of lanes, traps or caller state.

### MXCSR assumption

Both leaves in this section take their rounding mode from the caller. Their
theorems hold only when MXCSR selects nearest rounding with DAZ and FTZ clear.
This is the field `nearest : mxcsr &&& 0xe040 = 0` of
[`AsIf.X86.ISA.Machine`](../AsIf/X86/ISA/State.lean), so every such state has
it. No modeled instruction writes MXCSR. On the 9950X the leaves give other
answers in other modes:

| Input | MXCSR | Correct | 41-byte leaf | 47-byte leaf |
| --- | --- | --- | --- | --- |
| `3f800001` | `5f80`, round up | `3f7fffff` | `3f800000` | `3f800000` |
| `00000001` | `1fc0`, DAZ set | `64b504f3` | `7f800000` | `ffc00000` |

### Overlap the wider operations

A second identity under nearest-even gives another compiler pattern.
Compute `y = RN64(RN64(√x) × RN64(1/x))` and narrow once. Both
wide operations now consume the same input. The additional rounding
matters to the proof. The generic bound on `|x y² − 1|` is
`6291457 / 2^73`, too large at the closest cut.
[WideParallel.bounds](../AsIf/Optimizations/WideParallel.lean)
uses the actual rounded square root there and improves the numerator
to 4309671, below 5034742. This calculation covers every exponent lift
of the reduced input `403a18e3`. No runtime correction is required.

[The 47-byte leaf](../kernels/x86_64/wide_parallel.S) leaves the
widened input intact for the square root while computing the reciprocal
in a second register. [WideParallelLeaf.run](../AsIf/Optimizations/WideParallelX86.lean)
identifies the instruction bytes and proves the modeled lane results
and return with stack permission, under the same
[MXCSR assumption](#mxcsr-assumption). The body clobbers only RAX, ZMM0
and ZMM1 in this model. It omits floating-point status updates.
The [live-image test](../tests/kernels/wide_root.cpp) at `d44d75b4`
checked both leaves on the same positive finite grid against integer
cuts and against one another on the 9950X. Every positive finite word
passed, including subnormals. Only the two assembly leaves have a byte
proof. The [timed vector kernels](../benchmarks/direct_x86.c) are
separately compiled intrinsics.

`make wide-root-text` checks the object, linked and mapped bytes.
The [driver](../tests/kernels/wide_root.cpp) then runs both leaves on
all positive subnormals, the interval [1,4) and selected lanes across
all normal exponents. It checks only positive finite lanes.
`make wide-root-full` additionally visits every positive finite word
in contiguous groups. Both modes require masked exceptions as well as
nearest rounding with DAZ and FTZ clear.

The product arrangement is prior work. It appears in
[CORE-MATH rsqrtf](https://gitlab.inria.fr/core-math/core-math/-/blob/df4d068f2408344133a0963b08b80ef6b0752fd2/src/binary32/rsqrt/rsqrtf.c).
The proof above only addresses nearest-even on positive finite
operands. It cannot justify dropping the library's corrections for
other modes. The formula also gives a different result at zero,
where the product has a zero and an infinite factor.

### How to check a minimum without trusting a search

[MidpointStrip](../AsIf/Optimizations/MidpointStrip.lean) and
[MidpointReplay](../AsIf/Optimizations/MidpointReplay.lean) let
a generator propose compact rows covering integer intervals.
Lean checks the coverage and arithmetic of each exclusion. The
[table](../AsIf/Optimizations/MidpointTables.lean) contains 107
pairs at a wider strict threshold of 150 U² in the squared
residual. Tightening the bound to U² leaves the single hit above.
The [independent integer check](../tests/oracle/midpoint_strips.py)
and a full grid scan cross-check the table. The tests substitute
empty strips for hits and damage boundaries. No table occurs in
the arithmetic kernels.

## Corrections for an estimate accurate to 2.5 U

For positive finite binary32 x and g with `|g√x − 1| ≤ 2.5 U`,
start both corrections with the same four rounded operations.

```
s = RN(x g)
e = RN(x g − s)
t = RN(1 − s g)
r = RN(t − e g)
```

The low product e is exact here. The two terms in r reconstruct
the residual of the **original** product, with the indicated
roundings. Using `x g` as the first product keeps a representable
scale even when squaring g directly could overflow. For every x in
the contract, either of these endings suffices.

| Ending | Independent of r | Uses r | Final operation |
| --- | --- | --- | --- |
| [One upward product](../kernels/cuda/direct_root.cuh) | `v = RN(1/2 + (9/32)t)` | `u = RU(r v)` | `RN(g + g u)` |
| [All nearest](../kernels/cuda/direct_nearest.cuh) | `v = RN(1/2 + (7/16)t)` | `u = RN(g r)` | `RN(g + v u)` |

Both use seven arithmetic instructions after an estimate when each
rounded operation lowers to one instruction. The correction factor
can be computed at the same time as r. The last two operations have
different dependencies in the two rows.
[LateIEEE.positive](../AsIf/Optimizations/LateIEEE.lean) and
[HalleyIEEE.positive](../AsIf/Optimizations/HalleyIEEE.lean) prove
these binary32 word statements. The latter also handles a possibly
tiny product in u. For the second row the sharp uniform error bound
excludes its endpoint. That endpoint is the positive b for which
`(1 + bU)² = 4 × 24392134 × 19677504² / 2^75`,
between 2.557827240765626 and 2.557827240765627. At equality
`x = 403a18e3`, `g = 3f1620a0` gives `3f16209f`, one step high.

The coefficients come from a finite search plus a separate proof.
At radius 2.5 the [integer search](../tests/oracle/direct_finish.py)
checks the following intervals of coefficients c on **371 pairs
near the hard cuts**. The endpoints are hexadecimal integers in
units of 2⁻²⁵. Monotonicity for each fixed pair permits a binary
search. Test the steps immediately outside the intervals as well.

| Formula for v and ending | First | Last |
| --- | --- | --- |
| `RN(1/2+c t)` with upward product | `896c6e` | `9b5b96` |
| `RN(1/2+c t)` with all-nearest products | `d3700c` | `e7f881` |
| `RN(1/2+c r)` with all-nearest products | `c00001` | `e130ed` |

The intervals describe those cases only. The proofs above certify
the chosen constants globally. [MPFR checks](../tests/oracle/direct_mpfr.c)
independently exercise the rounding boundaries. The usual series
coefficient 3/8 fails with the second ending at `x = 407ffffe`,
`g = 3effffff`. This does not refute schemes that start with a
different estimate or evaluate a different polynomial.

## Can we remove another operation?

Try finishing the same residual with just

```
u = RN(r/2 + 5 × 2^-50)
z = RN(g + g u)
```

This uses two fused operations and no data table. It has a sharp
uniform guarantee for
`(1 + bU)² < 4 × 12200505 × 27823130² / 2^75`, or roughly
`b < 1.8089859328`. Use the exact inequality near the boundary.
[LinearIEEE](../AsIf/Optimizations/LinearIEEE.lean) proves both
directions. Equality fails at `3fba2a39` with seed `3f54460d`.
Even when b increases to 2.5, the **complete** failure set consists
of the [nine reduced pairs](../tests/oracle/linear_witness.h) and
their representable exponent shifts. Each error is one step low.
There are two distinct ways to exploit this.

### Qualify a fixed estimate function

For a deterministic function of the input word satisfying the error
bound **everywhere**, one can check only the projected inputs. Either
run the complete lane on them or query its estimate and reject the
forbidden pairs. If the estimate can depend on thread, execution mode,
backend, input history or call site, the condition must be justified
for each context. Passing a short test never establishes a global
error bound.

| Uniform relative bound | Reduced failing pairs | Reduced inputs | Normal probes | Including subnormals |
| --- | ---: | ---: | ---: | ---: |
| 2.5 U | 9 | 6 | 762 | 767 |
| 2.05 U through 2.20 U, inclusive | 6 | 4 | 508 | 511 |

The [PTX instruction specification](https://docs.nvidia.com/cuda/parallel-thread-execution/index.html#floating-point-instructions-rsqrt)
gives `2^(-22.9)`, or `2^1.1 U`, for `rsqrt.approx.f32`. Use the second
row for that bound. For the `.ftz` instruction restrict the domain
to normals. [LinearPTX](../AsIf/Optimizations/LinearPTX.lean)
checks tenth-power inequalities to bracket the radius and supplies
a contract via its rational upper cut. The retained representatives
are `3fba2a39`, `3fdae942`, `3fed3230` and `407ffffe`. The three
extra words are `000ed323`, `003b4c8c` and `007fffff`.

Why test 127 exponent shifts of each representative? No scaling law
for the estimate was assumed. [LinearProbe](../AsIf/Optimizations/LinearProbe.lean)
proves a lower bound for passing lists of direct lane tests with
these hypotheses. Every subset of the listed inputs can fail.
For example, omit `000ed323`. One can change the seed only there,
keep the error bound and fail that input. Under the PTX bound,
[`minimum` and `normal_minimum`](../AsIf/Optimizations/LinearPTX.lean)
give 511 probes over positive finite words and 508 for positive
normals alone. These are worst-case minima for passing lists of lane
tests on deterministic functions. A documented relation
between estimates could reduce the minimum. An empirical match
on the probes alone gives no such relation elsewhere.

### Improve the seed before the short ending

The [x86 implementations](../kernels/x86_64/direct_root.h) at
`bde267eb` first reduce x to [1,4) by adjusting its exponent.
The AVX2 path uses a seed with relative error at most 1.5 × 2⁻¹².
It forms `s₀=RN(xg)`, `r₀=RN(1−s₀g)`, `p=RN(1/2+3r₀/8)`,
`q=RN(g r₀)` and `y=RN(g+q p)`. It then runs the six operations
above with y in place of g.
[DirectIEEE.positive](../AsIf/Optimizations/DirectIEEE.lean)
covers this graph, the lift of small inputs and exponent adjustment.
The proof requires the seed bound **on the reduced value**.
[DirectCubic](../AsIf/Optimizations/DirectCubic.lean) bounds the
unrounded update, proves adjacency to each relevant cut, and checks
a band of final biases. Omitting the bias invalidates the argument.

The AVX-512 path here assumes relative error at most 2⁻¹⁴. With
`h=x/2` it forms `a=RN(g²−9U/8)`, `d=RN((1/2−3U/2)−h a)`,
`y=RN(g+g d)`. Its second stage uses the compensated square of y,
`s=RN(y²)`, `e=RN(y²−s)`, `t=RN(1/2−h s)`, `r=RN(t−h e)` and
`z=RN(y+y r)`. Changing the offsets can alter the last bit.
[RootError.prefinal14](../AsIf/Optimizations/RootError.lean)
bounds the prefinal squared residual assuming the specified errors.
The [integer search](../tests/oracle/direct_seeds.py) checks the
remaining hard cases and [MPFR](../tests/oracle/direct_mpfr.c)
checks the endpoints. This proof and finite computation still need
a complete link to the word graph. Treat this path separately from
the AVX2 proof.

Across the two drivers, [full sweeps](../tests/kernels/rsqrt_cr.c)
on the Ryzen 9 9950X agreed for all 2³² words in contiguous blocks
with Clang 23.1.5 and GCC 16.2 at `bde267eb`. The mixed-value wrapper
selects signed infinities for zero, positive zero for +∞ and quiet
NaNs by class for NaNs and negative nonzero inputs. The sweeps
include these cases. They establish neither flags nor all possible
groupings. Assume DAZ and FTZ off. The
[Intel instruction reference](https://cdrdv2-public.intel.com/782156/325383-sdm-vol-2abcd.pdf)
distinguishes `VRSQRTPS`, which treats denormal inputs as zero, from
`VRSQRT14PS`, which can accept them with DAZ disabled.

The [current targets](../tests/oracle/targets.mk) build these drivers
with Clang. `make direct-full` checks results over all words.
`make direct8 direct16` checks the hardware seed bounds over [1,4).
It also checks kernel outputs on tails and selected mixed inputs.
The GCC result above belongs to the earlier build.

### Skip exponent reduction on x86

For AVX2 the same five rounded operations of the cubic prefix work
on the input's original exponent. [UnscaledCubic.refined](../AsIf/Optimizations/UnscaledCubic.lean)
gives a new estimate within `1.51 U` from any seed within `6144 U`.
The proof bounds the exponents of the intermediates, including a
product of a small residual and the estimate. Positive subnormal
inputs still need lifting for `VRSQRTPS`. The control without that
step fails even at the smallest input.

For AVX-512 take the estimate g from `VRSQRT14PS` and form

```
s = RN(x g)      h = g/2
d = RN(1/2 − h s)
y = RN(g + g d)
```

Halving the seed is exact. Halving x instead can lose bits.
[Plain14.update_bound](../AsIf/Optimizations/Plain14.lean) gives
`1.594 U` from `1024 U`, including subnormal inputs. Its
`positive_1857` theorem also admits `1857 U` by a weaker intermediate
guarantee. Both widths use the same [six-operation correction](#can-we-remove-another-operation)
after refinement. The AVX-512 path removes normalization, restoration
and the shifted square trick. It executes one more floating-point
instruction than the reduced kernel.

On z at `308640a4` both widths passed all 2³² input words under
Clang 23.1.5 and GCC 16.2 with gradual underflow. For positive finite
inputs the [driver](../tests/kernels/rsqrt_cr.c) also checked the
hardware estimates and refinements against
[integer bounds](../tests/kernels/direct_seed.h). Those observations
support the seed hypotheses on this CPU. Lean does not prove the
implementation of either estimate instruction or the compiler's
lowering of the intrinsics.

`make unscaled-full` checks both widths. The corresponding word
theorems [`UnscaledCubic.lifted`](../AsIf/Optimizations/UnscaledCubic.lean)
and [`Plain14.positive`](../AsIf/Optimizations/Plain14.lean) assume
relative error at most 3/8192 after the AVX2 lift and 2⁻¹⁴ for the
AVX-512 input, respectively.

### CPU performance across workloads

Serial widening uses a packed double square root and a divide, so it is a weak
baseline. The reduced kernel of this project is the stronger one, and it wins
the 16-lane hot map. No binary64 estimate with Newton refinement was timed.

The [trial plan](../benchmarks/direct-x86-plan.md) fixed the comparison
against serial widening before timing. See the [evidence reader](../benchmarks/direct_x86_evidence.py)
and [replay instructions](running.md#direct-x86-trials). The accepted
repeats used `c8c93b07`, a pinned physical core of the Ryzen 9 9950X
and Clang 23.1.5. All inputs and outputs were regenerated with
[integer arithmetic](../benchmarks/direct_x86_reference.py), including
the full acceleration recurrence. Clang emitted packed double square
root and division for the plain source loop at both preferred widths.
The explicit serial loop was the faster widening baseline on the
AVX-512 hot map. Its median time across the six paired comparisons
was 0.275 ns per element versus 0.062 for the unscaled kernel.

The [forward](../benchmarks/evidence/dx16-core.tar.gz) and
[reverse](../benchmarks/evidence/dx16-core-alt.tar.gz) layouts both
pair the unscaled kernel separately with each baseline. The primary
comparison used 4,096 ordinary inputs and width 16.
Each cell is a median of 30 paired time ratios with a 95% paired
bootstrap interval. Each layout was run once. Intervals measure
within-session variation and do not cover machine-to-machine variation.

| Seed | Forward link order | Reverse link order |
| --- | --- | --- |
| 11 | 4.428 [4.401, 4.472] | 4.490 [4.380, 4.544] |
| 29 | 4.450 [4.407, 4.490] | 4.477 [4.394, 4.544] |
| 47 | 4.452 [4.397, 4.488] | 4.450 [4.401, 4.496] |

Here are ranges of the six medians, baseline time divided by
unscaled time. Each baseline got its own paired measurements. A
value below one favors the baseline. The reduced path uses its own
width-specific algorithm from the preceding section.

| Workload | Serial widening, 16 | Reduced, 16 | Serial widening, 8 | Reduced, 8 |
| --- | --- | --- | --- | --- |
| Hot map | 4.43–4.49 | 0.939–0.952 | 3.76–3.78 | 1.153–1.159 |
| Streaming map | 1.267–1.273 | unmeasured | 2.35–2.42 | unmeasured |
| 16 dependent channels | 1.399–1.400 | 1.070–1.072 | 1.278–1.283 | 1.172–1.175 |
| Normalize triples | 2.04–2.10 | 1.036–1.044 | 2.16–2.18 | 1.151–1.157 |
| 1,024 softened particles | 1.789–1.794 | 1.012–1.017 | 1.655–1.659 | 1.155–1.157 |

The older reduced positive path remains faster on the 16-lane hot
map. At that width the small gains over the reduced path on dependent
channels, triples and particles need a [second session](retime.md)
before they can support a performance decision. Overlapping the two double operations helped the
dependent baseline, yet the candidate still won by 1.278–1.280× at
width 16. For the hot map, scalar CORE-MATH at `df4d068f` took about
2.20 ns per element in the separate call loop. It supports a broader
contract.

The exceptional wrapper adds work. On ordinary inputs the ratio of
unwrapped to wrapped time was 0.949–0.956 at width 16. With 3, 3
and 2 subnormal lanes per 4,096 values, the wrapped kernel still
won against serial widening at both widths. With **all** inputs
subnormal the ratio of widening to wrapped time was 4.22–4.27 for
width 16 and **0.610–0.680** for width 8. The latter still multiplied
each subnormal by 2²⁴ before invoking `VRSQRTPS`.

Two attempted sessions are excluded. The combined run failed
[the stricter replay](../benchmarks/direct-x86-plan.md#rejection-and-repeat-protocol).
In the per-layout repeat, the first 8-wide forward run also failed.
CPU 30 recorded 2,468 ticks over 24.773 s. The entire layout was
rerun. Both rejected records remain [negative tests](../benchmarks/test_direct_x86_evidence.py).
The 80 ms consistency tolerance is an experimental policy. The Linux
[accounting documentation](https://man7.org/linux/man-pages/man5/proc_stat.5.html)
describes limitations of individual counters. The discrepancies have
no established cause here.

### Avoid subnormal arithmetic on AVX2

For a positive subnormal with fraction u the real input is
u × 2⁻¹⁴⁹. The result of the [multiplication](../kernels/x86_64/direct_root.h)
by 2²⁴ is normal, yet one operand is subnormal. Two substitutions
avoid presenting that operand to any arithmetic instruction.

* **Conversion.** Double the integer word. Since 0 < 2u < 2²⁴,
  a signed conversion to binary32 gives 2u exactly. That is x × 2¹⁵⁰.
  Add 75 to the exponent of the rounded inverse root.
* **Subtraction.** OR in the word for 2⁻¹⁰², then subtract 2⁻¹⁰².
  The difference u × 2⁻¹²⁵ is normal and exact. The old exponent
  correction of 12 still applies.

[FastLift.positive and subtracted_positive](../AsIf/Optimizations/FastLift.lean)
prove the selected positive lane through exponent restoration,
assuming the estimate bound on the actual lifted operand. The same
[integer conversion and bias techniques](https://fgiesen.wordpress.com/2012/03/28/half-to-float-done-quic/)
are known in format conversion. The question here is whether they
pay for themselves within a fully rounded kernel. At `c4d1b1b6`
Clang 23.1.5 and GCC 16.2 on z each passed all 2³² input words for
both wrappers, with independent seed and refinement checks on every
positive finite input. NaNs are compared by quiet class. Discarded
lanes can still affect flags. No change to the floating environment
or the nontrapping, value-only contract is required.

`make direct-lifts-full` repeats the value and seed checks with Clang.
For positive subnormal x the subtraction gives exactly x × 2²⁴.
The [staged square-root lift](staged-root.md#removing-subnormal-inputs-to-square-root)
uses a different exponent adjustment with scale 2¹²⁶.

The [follow-up](../benchmarks/direct-x86-plan.md#follow-up-on-avx2-subnormal-operands)
at `0017692c` used the same CPU, Clang, controls and paired protocol.
The map disassembly contains `VCVTDQ2PS` or `VORPS` and `VADDPS`
with a negative bias in place of the scaling multiply. Below are
ratios of multiply-wrapper time to replacement time on 4,096 positive
subnormals. Brackets give paired bootstrap 95% intervals. Each cell
has 30 blocks. Both [forward](../benchmarks/evidence/dx-lifts.tar.gz)
and [reverse](../benchmarks/evidence/dx-lifts-alt.tar.gz) link orders
passed the CPU accounting checks.

| Layout | Seed | Conversion | Subtraction |
| --- | ---: | ---: | ---: |
| Forward | 11 | 2.615 [2.608–2.638] | 2.292 [2.259–2.321] |
| Forward | 29 | 2.590 [2.573–2.602] | 2.344 [2.329–2.358] |
| Forward | 47 | 2.725 [2.687–2.767] | 2.514 [2.474–2.548] |
| Reverse | 11 | 2.909 [2.869–2.951] | 2.649 [2.591–2.694] |
| Reverse | 29 | 2.977 [2.958–3.012] | 2.719 [2.628–2.776] |
| Reverse | 47 | 2.957 [2.913–2.984] | 2.665 [2.615–2.730] |

Conversion cost about 0.286 ns per element and beat serial widening
by 1.866–1.870×. The old multiply wrapper varied from 0.738 to 0.850 ns.
The link-order sensitivity of this baseline limits the precision of
the comparison. No assist counters were measured.

One subnormal at the start of **each** eight-lane vector was enough
to see 2.71–3.16× for conversion against multiply. With only 2–3
such lanes in the whole array the ratio fell to 1.013–1.031.
For conversion on all-normal inputs the ratios ranged from 0.998 to
1.002. If the caller already
guarantees positive normal inputs, omitting the wrapper is faster
still. These hot maps give no estimate of subnormal prevalence or
speedup in applications.

### Why a common affine correction cannot work at the PTX bound

The [three-point obstruction](../AsIf/Optimizations/RootAffine.lean)
targets `u=round(a r+b)` with a common pair of binary32 coefficients,
then `RN(g+g u)`. These three input and seed pairs use two distinct
input words. Each seed has relative error below 1.809 U.

| Point | Input | Seed | Required result |
| --- | --- | --- | --- |
| A | `3fba2a39` | `3f54460d` | `3f54460c` |
| B | `403a18e3` | `3f16209e` | `3f16209e` |
| C | `3fba2a39` | `3f54460a` | `3f54460c` |

For each point, pull the final rounding interval back through the
rounded correction. For a fixed correction mode, A and C force the
chord through their exact corrections above the upper cut at B.
This excludes any concave pre-rounding function of r taking values
on the binary32 product grid. For affine corrections the discrete
slope restriction excludes even changing the correction mode
between points. Rounding of s, t and r may vary independently.
The low product e and final FMA use RN. Each two of the three
points admit an affine solution. A and C use different seeds at
one input, so this is an obstruction to a **uniform** correction,
not a failure of any particular GPU. The result leaves open
different residuals, extra arguments and other instruction sequences.

## What ran on NVIDIA hardware

Two private Colab runs used a Tesla T4, sm_75, 40 SMs, 15,360 MiB
reported by the driver, driver 580.82.07, CUDA runtime and driver
API 13.0, NVCC 13.0.88, and G++ 13.3. The
[direct protocol](../benchmarks/direct-cuda-plan.md) and
[force protocol](../benchmarks/force-cuda-plan.md) preceded their
respective measurements. The baseline is CUDA
[`__frsqrt_rn`](https://docs.nvidia.com/cuda/cuda-math-api/cuda_math_api/group__CUDA__MATH__INTRINSIC__SINGLE.html).
Use ordinary precise settings with implicit contraction disabled.
Explicit FMAs remain fused. An earlier direct run is excluded because its
output files were lost.

* **Direct, `2a2990c0`.** The
  [retained run](../benchmarks/evidence/direct/t4.txt) agreed with
  the [integer oracle](../tests/colab/root_oracle.h) at every positive
  finite input for the intrinsic, the upward algorithm, the linear
  shortcut on this GPU, and the widened calculation. The normal-only
  upward variant agreed for all 2,130,706,432 normals. The general
  estimate exceeded 1.75 U on 1,501,058 inputs. The sufficient uniform
  argument at 1.75 U cannot by itself justify the linear result here.
  Incorrect answers injected by flipping one bit were detected for
  all 8,388,608 inputs in the control binade. The staged expression
  disagreed exactly as in the [separate census](rsqrt-cr.md).
* **Force, `601569a8`.** The
  [retained run](../benchmarks/evidence/force/t4.txt) checked every
  normal input for the upward, all-nearest and linear normal-only
  kernels. It also passed the [767-input and 762-input qualification
  checks](../benchmarks/evidence/force/asif-force-check.00).
  The observed estimates scaled exactly by powers of two
  across those particular lifts. Deliberately substituting all 1,152
  forbidden input/estimate combinations, including 1,143 normal
  combinations, gave the expected one-step deficits.
  Qualification medians were 6.656 and 8.432 µs. These event times
  include the full lane, the bound check and writing seed words.
  They exclude setup, transfers and the host comparison. This run
  used the broader lists. The smaller PTX lists are a later deduction.

### Tiled force calculation

Each target sums all source particles in order. The squared distance
uses three nested FMAs and positive softening 2⁻¹². With coordinates in
[−1,1), the distance argument is always normal. Thus a compiler or a
programmer can use the normal-only estimate without adding a dynamic
guard. Keep the multiplications for the cube, mass, and the three
acceleration updates in the [specified order](../benchmarks/force-cuda-plan.md).
This is one all-pairs kernel with shared-memory reuse. No integration,
tree construction or model inference is timed.

All six admitted arms matched before timing. The CPU reference
generated before the run and the 12 GPU frames agreed on all input
and output digests, including the second tile geometry. The full
[CPU recurrence](../tests/oracle/force_reference.cpp) uses binary64
square root and division with the proven narrowing rule, and shares
the input generator. A separate [integer replay](../benchmarks/force_reference.py)
regenerates the inputs and checks all 144 retained acceleration
triples, representing 3,145,728 interactions. Its root check uses
integer square root and an exact midpoint comparison. The two
checks have different coverage. Only digests and samples of the
GPU arrays were retained. The 32-bit position mixer is
[Chris Wellons's lowbias32](https://github.com/skeeto/hash-prospector/blob/master/README.md).

At 40,960 particles, tile 128, unroll four, ratios divide intrinsic
time by candidate time **within each shuffled block** in the
[force records](../benchmarks/evidence/force/asif-force-times.00). Event times
are separate medians. The primary comparison was the normal-only
upward variant. The intervals resample 90 blocks from three seeds
within one allocation and one build. They omit between-machine variation,
serial correlation and selection effects among secondary contrasts.

| Root implementation | Median ms | Median paired ratio | Bootstrap 95% |
| --- | ---: | ---: | ---: |
| CUDA intrinsic | 11.552 | 1 | reference |
| General upward | 10.191 | 1.141 | 1.137–1.167 |
| Normal upward | 9.488 | 1.244 | 1.216–1.297 |
| Normal all nearest | 9.905 | 1.241 | 1.158–1.274 |
| Normal linear, qualified here | 9.168 | 1.300 | 1.281–1.349 |
| Widened operations | 234.280 | 0.050 | 0.047–0.054 |

The raw estimate took 6.400 ms but changed 78,163 to 78,502 of
122,880 acceleration words per seed. It is an accuracy control.
The primary result is noisy. The ratio of the two medians is 1.218. The
candidate lost 13 of 90 blocks, and the middle half of the block ratios runs
from 1.08 to 1.44. The runs with 20,480 particles are cleaner: 2.876 → 2.246 ms
with tile 128 and 2.700 → 2.109 ms with tile 256, paired ratios 1.287 and 1.284,
with no losing block. At 4,096 particles the ratio was 2.195 (0.308 → 0.140 ms).
These shared cloud measurements do not extend to other workloads or devices.

In the [earlier direct experiment](../benchmarks/evidence/direct/asif-direct-times.00)
the primary four-chain test
gave 1.472× [1.469, 1.475] for the general upward sequence. Repeated
roots converge near one. The streaming map (1.000×), mixed map
(1.000×) and three-component normalization (0.999×) showed little
change. The wide path lost on every shape tested on this T4.

### What explains the difference?

[Disassembly replay for the chains](../benchmarks/direct_graph.py)
and [for the force kernel](../benchmarks/force_graph.py) checks
register dependencies and rounding modifiers. In an unrolled
force update the normal upward variant and the CUDA intrinsic both
use one `MUFU.RSQ` and eleven `FFMA` instructions per source,
including the force arithmetic. The intrinsic also has exponent
handling and control flow. Avoiding those instructions is a plausible
cause of the gain. The result does **not** isolate the benefit of
changing the polynomial. A version of the intrinsic's own method limited to
normal inputs was not timed.

The force checker traces the candidate arithmetic inside one
unrolled body assuming valid inputs and carried sums. It checks
static signatures for the library baselines. The listing, PTX,
source hashes and device results are separate evidence. This
trusts the disassembler and leaves pointer setup, byte decoding,
outer control flow, scheduling and the instructions actually
executed by the driver outside the proof.

### Register mutations in the T4 readers

The original listing readers accepted discarded results and an overwritten
counter. To challenge the [pointwise listing](../benchmarks/evidence/direct/asif-direct-code.00)
or the [force listing](../benchmarks/evidence/force/asif-force-code.00), rename `R7`
in pointwise arm 2, or `R33` in force arm 2 with tile 128 and unroll 4,
consistently to `RZ`. On sm_75 this is the
[zero register](https://www.pnfsoftware.com/blog/reversing-nvidia-cuda-sass-code/),
so the computed reciprocal root is lost, yet the symbolic expression still
matches. Renaming `R33` to `R7` in the force body makes the next increment read
a floating-point word instead of the loop counter. Replacing the loop predicate
by `PT` invalidates the branch test.

The [chain](../benchmarks/test_direct.py) and
[force](../benchmarks/test_force_cuda.py) controls apply these mutations with the
archive digest bypassed. Both checkers reject them. They restrict modeled writes
to ordinary registers of the right kind and width, reserve the integer counter,
and require each chain to start with its input in the assigned register. The
retained listings pass. `make bench-test` runs the mutation controls.
`make evidence-math` replays the retained device and x86 records.
The mutations change only disassembly text. They were neither assembled
nor run on the GPU.

## Prior work and open comparisons

**Binary64 followed by one narrowing.** The result is mathematically expected,
and close relatives are published.

* [Iordache and Matula](https://search.isc.ac/inventory/49/2780281.htm), in
  their abstract, prove only a bound of order `3p` bits for the reciprocal
  square root and report that about `2p` usually suffices in small tests. A
  search of the midpoints for this format is therefore still needed.
* [Reynolds](https://gist.github.com/Marc-B-Reynolds/9fb24a7a4ee915e6e973bf9f4d08c404)
  gives `(float)sqrt(1.0/(double)x)` with the comment that promotion to double
  is correctly rounded. It takes the reciprocal first and offers an optional
  MPFR check, with no proof.
* [Roux's theorem](https://jfr.unibo.it/article/view/4359) covers double
  rounding of single operations, not this composition.
* CORE-MATH uses the product arrangement above.

A proof of either order of operations used here was not found. Priority is
unresolved.

**Corrections of an estimate.** Exponent reduction, error-free products, Newton
and Halley refinement and hard-case searches are established techniques.

* [Borges](https://arxiv.org/abs/2112.14321) analyzes a compensated Newton step
  and an extra Halley correction.
* [Borges, Jeannerod and Muller, ARITH 2022, §V-A2](https://inria.hal.science/hal-03728088/document#page=8)
  identify `12196067 × 2^-22` (`403a18e3`) as the unique binary32 input
  in `[1,4)` giving equality in their comparison of rounded residuals.
  They show their estimate is already correctly rounded in that case.
  The input was known. The comparison in that paper and the seed
  intervals here ask different questions.
* A [public 2025 CUDA discussion](https://forums.developer.nvidia.com/t/frsqrt-rn-is-not-accurate-0-5ulp-i-found-a-number/354143)
  records the same input and conflicting reports. The T4 results here agree
  with `3f16209e` and show no failure there.

The sharp seed intervals and the short lists of qualifying inputs were not
found elsewhere. Their priority is unresolved. Not all published algorithms
were timed.

[Replay instructions](running.md#direct-reciprocal-square-root)
