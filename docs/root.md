# Comparing a rounded square root without computing it

Consider a filter `sqrt(x) < y`, where both operands have the same binary
format and the result of the square root is rounded to nearest, ties to
even. The comparison is the only observable. We want the same Boolean,
even one input unit from a decision boundary. This excludes programs
that inspect floating-point status, require traps or observe `errno`.
Inputs and outputs use gradual underflow.

The arithmetic is [prior work](#prior-work). What is added here is the rule
for each comparison separately, its proof on all words, and a pass that needs
no fast-math flag. On LLVM 23.1.5 the pass
[declines most BF16 inputs](#limits-of-the-pass).

An example in binary32: `x = 0x40100001`, `y = 0x3fc00001`. The rounded
square root equals `y`, so the test is false. The rounded square of `y`
is `0x40100002`; comparing `x` with that value would return true. Neither
input is near underflow or overflow.

## Rule

For finite `x ≥ 0` and finite `y > 0`, let `a` be the immediately
preceding floating-point value below `y`. Then

```
RN(√x) < y   ⇔   x ≤ a · y   ⇔   x ≤ RD(a · y).
```

`RN` is round-to-nearest, `RD` rounds toward negative infinity, and the
middle product is exact. For `≤ y`, use the product of `y` and its
successor. This includes `y = 0`. The largest finite threshold and
infinity require separate handling. For a constant threshold, even the
directed rounding takes place at compile time.

The input guards matter even far from a rounding boundary. At `x = −1`
and `y = 1` the product test accepts, but the square root is NaN and
ordered `<` is false. The [all-word rule](../AsIf/Optimizations/RootCompare.lean)
classifies signs and exceptional words before applying the product test.

### Why the adjacent product works

Write `s = y − a`. The midpoint between the two possible results is
`a + s/2`. Its square is `a·y + s²/4`. An admissible input **strictly
above** `a·y` is at least `a·y + s²`. Thus no halfway case can occur.
The extra quarter step drops out of the comparison.

Here is the spacing argument in the proof. Measure numbers in units
of the smallest subnormal `u = 2⁻ᵠ`, and products in units of `u²`.
The scaled step `S = s/u` is a power of two. Both adjacent operands
are integer multiples of `S`. If `S = 1`, the claim follows immediately
from integrality. Otherwise `a/u ≥ n·S` where `n` is the number of
fraction patterns. The scaled product is at least `2n·S²` since `n ≥ 2`.
Writing `T` for the spacing at `x` in units of `u`, the scaled input
`x/u²` is below `2n·T·2^q`. Consequently `S² ≤ T·2^q` when `x > a·y`.
Both are powers of two, so `S²` divides `T·2^q`. Both the input and
product are multiples of `S²`, giving the gap.

## Evidence

* [Grid.root_correct and Grid.root_optimal](../AsIf/Float/Root.lean)
  give a terminating reference algorithm using squared arithmetic
  midpoints and prove strict nearestness against every competing point.
  `root_gap` proves the spacing result for a family of binary grids.
* [Grid.down_maximal](../AsIf/Float/Directed.lean) proves the directed
  result is the largest representable finite value below or equal to
  the exact product, including saturation and subnormal results.
* [RootCompare.correct](../AsIf/Optimizations/RootCompare.lean) covers
  all sign and magnitude patterns. It accounts for both zeros,
  ±∞, negative radicands and both NaN classes using the comparison
  projection in [Format](../AsIf/Float/Format.lean). `binary32` and
  `binary64` quantify over both words and the four predicate bits
  (equal, greater, less, unordered). A negative nonzero input or NaN
  yields unordered; a negative nonzero threshold is below every valid
  result. Payloads and zero signs are invisible to these comparisons.
  `certificate_iff` checks a supplied cut by testing adjacent values.

The definitions use exact integer arithmetic. The theorems do not by
themselves establish how a compiler matches IR or which bytes execute.

### Prior work

The adjacent-product criterion is the **Tuckerman rounding test**.
P. W. Markstein describes it in [*Computation of elementary functions on
the IBM RISC System/6000 processor*](https://doi.org/10.1147/rd.341.0111)
(1990), equation (10) and the subsequent discussion of `x − g² = ±g`.
It decides whether a candidate square root is rounded correctly. Here
we use each endpoint independently to eliminate an operation whose only
observable is a comparison. For the general no-midpoint result, see
[Jeannerod, Louvet, Muller and Panhaleux](https://doi.org/10.1109/TC.2010.144)
(2011), §2.1. [Kahan's 1996 test note](https://people.eecs.berkeley.edu/~wkahan/SQRTest.pdf)
explains why random testing alone misses near-midpoint cases.

Compilers already fold some of these comparisons.

* [GCC `match.pd`](https://gnu.googlesource.com/gcc/+/5e9057c66637d0799fd249f0fce965febcac3128/gcc/match.pd#8991)
  handles constant thresholds only under `flag_unsafe_math_optimizations
  && !flag_errno_math`. Its general case starts from a rounded square and
  checks square roots at that value and possibly a neighbor.
* LLVM 23.1.5 folds only a [zero threshold](https://github.com/llvm/llvm-project/pull/101626),
  without a fast-math flag. Related discussions are
  [#55918](https://github.com/llvm/llvm-project/issues/55918) and
  [#91707](https://github.com/llvm/llvm-project/pull/91707).

A search of both compilers found no exact fold for general thresholds that
works without a fast-math flag. The criterion and the idea of folding these
comparisons are not new.

## Dynamic thresholds

The product in the middle of the rule can be compared **without rounding
it first**. Form the residual with one fused operation. Here `u` and `f`
reinterpret a lane as an unsigned integer or floating-point number of
the same width, `S` is the sign bit, `I` the positive infinity word,
and all integer arithmetic wraps. `smax` interprets both words as signed.

```
lt: a = f(smax(u(y), 0) - 1)
    d = fma(a, y, -x)
    return (x >= 0) && (u(d) <= I)

gt: a = f(umin(u(y) + 1, I - 1))
    d = fma(a, y, +0.0 - x)
    return (x >= 0) && (u(d) + S <= I)
```

These are ordered strict comparisons, using ordinary nearest-even
rounding. For `lt` the integer comparison accepts +0 through +∞.
For `gt` adding `S` flips the sign bit, selecting −0 through −∞.
Neither admits a NaN of either sign. This distinction matters:

* At binary32 `x=0x00000001, y=0x1a3504f3`, the rounded root equals `y`.
  The exact lower residual is negative but rounds to **−0**. A floating
  `d >= 0` would accept the input incorrectly.
* At `x=+0, y=−0`, the upper product is −0. Computing `-x` gives −0,
  so the sum has the wrong sign. `+0.0 - x` gives +0 for both zeros.
  Opposite signs cancelling exactly give +0 in nearest mode.
* For `lt`, either zero or a negative threshold makes the predecessor
  operand an all-ones NaN. For `gt`, the integer minimum makes a
  negative nonzero threshold multiply a positive finite value. At the
  largest finite threshold the saturated product is at least as large
  as every finite input. Two positive infinities produce an unordered
  residual and neither strict test succeeds.

An alternative uses an FMA rounded toward −∞, followed by the ordinary
ordered comparisons `d >= 0` or `d < 0`. A negative nonzero residual then
rounds to at most the negative minimum subnormal; either zero sign is
accepted by `>= 0`. The square root being replaced is always nearest-even.
Flushing subnormal inputs or changing the rounding mode invalidates the
stated contracts. FP status flags can differ, even for finite arguments.

[Fused](../AsIf/Float/Fused.lean) defines multiplication and addition
with exact signed integers, zero signs and extended values. Finite results
use [bounded nearest-even](../AsIf/Float/Round.lean) or [directed](../AsIf/Float/Directed.lean)
rounding with a single final rounding step. `Fused.inspect_write` proves
which sign tests survive this rounding. [RootFMA.correct](../AsIf/Optimizations/RootFMA.lean)
proves both variants against the arithmetic-midpoint root specification.
[RootFMA.filter_correct](../AsIf/Optimizations/RootBits.lean) covers
fixed-width integer operations, the intermediate subtraction and eight
strict/inclusive ordered/unordered predicates in the nearest-mode variant.
The two strict tests have separate binary32 and binary64 corollaries.
Theorems allow **any** NaN sign and payload; they do not establish the
semantics of a particular machine's FMA.

`make fused-isa` compares the executable arithmetic model with x86
`vfmadd213ss/sd {rn-sae,rd-sae}` and `vsqrtss/sd {rn-sae}`. On the Ryzen
9 9950X all 13,312 input triples agreed, including cancellation, overflow,
subnormal results and signed zeros. Only the NaN class is compared for
NaN outputs. The [test generator](../tests/isa/fused.c) uses the Cartesian
cube of 16 words and 2,560 additional triples per width. Its observation
stream had SHA-256 `50d2b379d3979c815a1f61c9b6b705860ddf3e65e376a12e059c9e9c5c144b24`
on this machine; other machines may choose different NaN payloads.

## LLVM 23 pass and translation check

`make plugin root-ir root-proof` builds [the pass](../llvm/AsIf.cpp),
checks IR shapes, and checks specific lowered expressions as follows:

1. [Generate](../tests/llvm/roots.py) 1,152 scalar functions: 18 thresholds
   × 16 predicates × binary16, BF16, binary32 and binary64. Alternate the
   operand order. Run `opt -load-pass-plugin=build/AsIf.so -passes=as-if
   -verify-each`. The pass uses LLVM's APFloat for the adjacent product.
2. Parse the resulting comparisons and Boolean instructions into
   [Filter](../AsIf/Semantics/Filter.lean). Use LLVM bitcasts to read
   decimal constants back as raw words. Independently propose the cuts
   with integer binary search. See `build/roots{,.after}.ll` and
   `build/CheckRoots.lean`.
3. Check each expression by kernel reduction. [RootCompare.sound](../AsIf/Optimizations/RootCheck.lean)
   proves acceptance implies equality with the reference for **every
   input word**. Each cut needs only two neighboring values. Boolean
   equality needs just the unordered case, rank zero, and one representative
   after each distinct comparison edge. `Filter.agrees_iff` proves sufficiency.
   Ranks extend from −∞ to +∞ and identify ±0. `Format.rank_bound`
   justifies stopping at +∞.
4. Negative controls perturb a cut, remove the nonnegative-input guard
   and replace the strict bound by the rounded square. All three must
   be rejected. These examples check the checker, including its failure path.

The pass targets single-use `llvm.sqrt`, ordinary IEEE denormal modes,
and a scalar constant or fixed-length vector splat. For narrow inputs
it also checks the binary32 denormal mode to allow for legalization
through binary32. It rejects strict FP functions,
approximate operations and explicit accuracy metadata. An operand which
could be `undef` or poison is frozen before duplication. Tests cover
some refusal cases and splat lowering. The rank model concerns **defined
floating-point inputs**. [Alive2](refinement.md) checks `undef` and poison
separately. The IR reader, the Python parser, optimization pipeline and machine code generation
are outside the proof. Kernel reduction covers the reflected scalar
expressions. There is no blanket proof of the C++ plugin.

For [dynamic roots with a frozen input](refinement.md#when-a-second-freeze-changes-the-result),
one target choice must justify the entire returned bit. A second
independent choice can make an ordered comparison with −1 succeed.

`-passes=as-if-fma` opts into dynamic binary32 and binary64 thresholds
for ordered `<`, `>`, `≤`, `≥` and their logical complements, in either
operand order. It retains constant folding. The pass makes no cost-model
claim: use a machine with fused multiply-add and check generated code.
`make root-proof` also [reflects](../tests/llvm/dynamic.py) 32 dynamic
scalar functions, including both potentially undefined and `noundef`
inputs. Each emitted sequence of SSA definitions must type-check against
`RootFMA.filter_correct` by definitional equality for arbitrary defined
input words. Integer literals are reduced modulo the width. Negative
controls change `+0.0 - x` to `-x` and decrease the upper bound by one.
The kernel checks concrete disagreements at `(+0, −0)` and `(+0, +∞)`.
As for the constant checker, this
checks parsed operations and leaves the parser and LLVM outside the
kernel. The vector test checks IR structure.

### Limits of the pass

LLVM 23.1.5 can lower a new `freeze bfloat` through an instruction that
flushes subnormals. `sqrt(x) > 2^-65` on a BF16 value loaded from memory
then gave 119 wrong answers in 65,536 on an `avx512bf16` target, although
the emitted IR was correct. The passes now
[decline a `bfloat` input](compiler-audit.md#bf16-loads-that-llvm-flushes)
unless LLVM proves it is neither undef nor poison. In practice this leaves
`noundef` arguments and loads. The BF16 functions in step 1 therefore take
`noundef` arguments. Binary16, binary32 and binary64 are unaffected.

## Compiled loops and boundary sweeps

`make root-native root-edges root-all` is an optional Linux x86-64 test
for a native AVX-512F/BW/VL host. [The build](../experiments/root/targets.mk)
feeds the **same** optimized [Clang loop IR](../experiments/root/filters.c)
to stock and transformed pipelines, then runs `default<O3>` and `llc -O3`
on both. The transformed pipeline inserts `as-if-fma` before that final
optimization. Use `-march=native -O3 -fno-fast-math -fno-math-errno
-ffp-contract=off -fno-lto -fPIC`. The library symbols are prefixed after
compilation. A separate [intrinsics implementation](../experiments/root/directed.c)
uses AVX-512 downward rounding for the two strict predicates.

On z, Clang/LLVM 23.1.5 emitted 24 stock loops with 72 static square-root
instructions in total (including tails). The transformed object had
56 fused multiply-add/subtract instructions and no square roots. In
`opt_root64_cgt` the vector comparison uses one broadcast threshold.
Inspect `build/root-{stock,opt,directed}.o.dis`.

The [native tests](../tests/llvm/native.c) passed:

* Per width, 2,097,152 generated pairs, a Cartesian grid of 22 edge
  words, and lengths 0–65 at 22 starting offsets. The independent
  predicate oracle uses an explicit hardware nearest-even square root
  and integer classification. Test all eight dynamic comparisons and
  two strict predicates each with a literal and a row-wide threshold.
  Include the two directed controls and both numerical counterexamples.
* For **every** adjacent nonnegative binary32 pair `a,b` from `+0` to
  `+∞`, use `x₀ = min(RD(a·b), lastFinite)` and `x₁ = nextUp(x₀)`.
  Check both `< b` and `> a` on both inputs with the stock, transformed
  and directed loops. All 2,139,095,040 pairs gave the expected transition.
* Independently sweep all 4,294,967,296 binary32 radicand words in
  permuted order, comparing stock and transformed `<` and `>` at the
  literal `0x3fc00001` and at one varying threshold per input.

The sweeps cover decision boundaries and individual radicands, leaving
most of the 2⁶⁴ possible pairs untested. The arithmetic theorem covers
all pairs; native execution and compiler testing supply separate evidence.

## Filter throughput

With an independent threshold per element and 2,048 warm inputs, the
LLVM pass accelerated ordered `<` by **2.003–2.056×** in binary32 and
**2.978–3.162×** in binary64. The large-array result for the same
operation was close to parity, including a small binary32 regression.
This is a loop producing one byte per input on one Ryzen 9 9950X core.
At 17 elements binary32 breaks even or loses.

[Plan](../benchmarks/root-plan.md), [replay](../benchmarks/README.md#first-cpu-study)
and [dynamic data](../benchmarks/evidence/root-dynamic.tar.gz), revision
`7e8bcbff6d511a3b3872ec98dbdbb2da2292bf7c`. Ranges span the six medians
from seeds 11, 29 and 47 and two link orders. Times are ns/element.
`opt` uses the pass; `rd` is the separate downward-rounding control.

| Dynamic | Stock time | `opt` time | Stock / `opt` | Stock / `rd` |
|---|---:|---:|---:|---:|
| binary32 `<` | 0.0545–0.0562 | 0.0271–0.0271 | 2.003–2.056 | 2.077–2.103 |
| binary32 `>` | 0.0540–0.0549 | 0.0303–0.0304 | 1.782–1.798 | 2.063–2.096 |
| binary64 `<` | 0.1749–0.1791 | 0.0568–0.0593 | 2.978–3.162 | 3.283–3.473 |
| binary64 `>` | 0.1760–0.1819 | 0.0619–0.0631 | 2.792–2.882 | 3.261–3.454 |

For binary32 `<`, first layout, seed 11: 2.015× [1.990, 2.050].
The separate 95% intervals include 2 in four of the six cells. Unordered
`ugt` was the weakest dynamic case, 0.988–1.009× for binary32 and
1.636–1.787× for binary64. Across the 24 functions the ELF `.text`
section grew from 4,544 to 9,148 bytes. The four directed controls
occupied 2,257 bytes and the four hoisted controls 3,200 bytes.
The [instrumented pass](../benchmarks/README.md#compiler-costs) took
about 130 µs per copy of the 24-loop module.

| Other `<` cases | binary32 speedup | binary64 speedup |
|---|---:|---:|
| [Near a rounding boundary](../benchmarks/evidence/root-near.tar.gz), dynamic | 2.199–2.233 | 3.237–3.514 |
| [Literal](../benchmarks/evidence/root-literal.tar.gz), next value above 1.5 | 3.166–3.416 | 4.392–4.663 |
| [Invariant](../benchmarks/evidence/root-invariant.tar.gz), pass | 2.552–2.573 | 3.739–3.880 |
| Invariant, compute one integer cutoff per call | 3.059–3.076 | 3.994–4.057 |
| [17 elements](../benchmarks/evidence/root-size.tar.gz), dynamic | 0.935–1.000 | 2.118–2.381 |
| 17 elements, compute one integer cutoff | 0.754–0.811 | 0.976–1.038 |
| 257 elements, dynamic | 1.873–1.959 | 3.048–3.252 |
| 65,539 elements, dynamic | 1.355–1.545 | 1.726–1.896 |
| [8,388,608 elements](../benchmarks/evidence/root-stream.tar.gz), dynamic | 0.983–0.992 | 0.999–1.009 |
| 8,388,608 elements, literal | 1.008–1.035 | 1.439–1.483 |
| 8,388,608 elements, compute one integer cutoff | 0.997–1.033 | 1.394–1.425 |

For invariant `>` the hoisted control reached 4.403–4.437× and
6.164–6.305× respectively at 2,048 elements. It includes setup,
which makes short rows less attractive. Larger dynamic filters read
two arrays. The data do not establish a memory bandwidth limit.
A [second session](retime.md) repeated the dynamic ratios. The literal `<`,
invariant and near-boundary ratios came out 5–12% lower with the same code.
The first `size` session was excluded when another CPU reached 78%
in an activity window. All 384 accepted comparisons, including every
predicate and control, are in the six archives.
