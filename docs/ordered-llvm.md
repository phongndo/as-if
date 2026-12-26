# Vectorizing an ordered sum at a narrowing conversion

A C loop squares in float, accumulates in double, divides by its length
and converts the mean back to float. The order of addition can change
the answer. A compiler can try a parallel sum and use it when the two
extreme possible ordered results narrow to the same word.

On the [first Inkling capture](inkling-rms.md) the experimental Clang
plugin cut time for 400 normalization calls from **478–484 µs to
77–85 µs** on one Ryzen 9 9950X core. Stock Clang keeps a serial chain of
double additions here, so it is a weak baseline. Against the best exact
alternative, eight rows added side by side, the ratio is 4.705–5.088. The
handwritten guard matches the plugin. Matrices of 128 × 32 lose to the row
tiles. With all rows ambiguous the plugin loses to Clang, and the tiles take
about a sixth of its time.

**Proof scope.** The [guard theorem](../AsIf/Optimizations/OrderedStripes.lean)
covers summation under its stated assumptions. No proof connects the timed
`normalize_rows` instructions to that theorem. See [claims 066 and 068](claim-coverage.md).

[Run the checks](running.md#ordered-compiler-trial) ·
[Timing plan](../benchmarks/ordered-plan.md) ·
[Arithmetic argument and a three-term counterexample](ordered-mean.md)

## What the pass changes

The [input program](../tests/llvm/ordered_mean.c) has no intrinsics in
the reduction. Compile it with and without
[OrderedMean.cpp](../llvm/OrderedMean.cpp). At the measured revision
`1f567dc636534e251f6180810def388b61c95415` the pass runs just before
vectorization at -O3, after loop simplification and loop-closed SSA.
It also has an explicit `opt` entry point.

1. Identify one rotated read-only loop with exactly the expected
   instructions and uses. The induction variable starts at zero and
   increments by one until equal to the limit. The other recurrence
   starts at positive zero and adds a widened rounded float square.
   The sole use outside the loop must convert to float, optionally
   after unsigned count division. A merge for the zero-trip path is
   allowed. The original exit evaluates this observation.
2. Try the alternative only for `32 ≤ n ≤ 2^32−1`. Feed complete
   stripes into four vectors of eight double accumulators. Merge
   corresponding halves, halving the stride from 16 down to 1. Add
   the last 0–31 squares in order. No masked or out-of-row loads.
3. Interpret the double sum as unsigned word `t` and let `d = n−1`.
   Require `t < 0x7ff0000000000000 − d`. Evaluate the observation at
   `max(t−d, 0)` and `t+d`, in parallel. Ordered float equality is
   sufficient here because these values are nonnegative with only
   positive zero. On success pass the tree result to the original
   exit. On failure run the original loop, paying for the second read.

[OrderedStripes.correct](../AsIf/Optimizations/OrderedStripes.lean)
proves the value result including stripe visitation, halving,
tail, unsigned count gate, wrapping upper endpoint, and ordered equality.
Its key ingredient is [the bound in representation steps](../AsIf/Optimizations/OrderDistance.lean)
for **any** two nonnegative trees on the same terms. Both the serial
and speculative sum lie inside the tested interval. Rounding after
division by the same positive count and narrowing preserve order there.
The theorem assumes fewer than 2⁶⁴ inputs and covers signed input
zeros, subnormals, infinities and overflowing squares. Its length
bound differs from the narrower count gate for the fast path.
It excludes NaNs. On the tested machines a NaN
or infinity in the sum takes the original path. NaN tests compare
class only.

## Conditions where the argument stops

This is an opt-in x86-64 prototype for round-to-nearest ties-to-even,
gradual underflow and unobserved exceptions. Speculation can set flags.
It requires ordinary memory with stable readable inputs for the
duration of the loop. The matcher checks address space, index size,
stride, plain loads, uses, function attributes and floating flags. It
declines strict FP, non-IEEE denormal attributes, volatile and atomic
loads, other uses of the wide partial result and most different loop
shapes. The presence of FTZ or DAZ in a caller's runtime environment
is outside the contract. Runtime configuration is not inferred from
the host instruction set.

The count originates in a constant or a `noundef` argument. Speculative
loads freeze the base and values before branching on their result.
Such a choice for indeterminate values requires a refinement argument
under the [LLVM memory and poison rules](https://llvm.org/docs/LangRef.html#freeze-instruction).
Lean proves arithmetic on lists. Matching, pointer provenance, poison
refinement, ABI, machine lowering and compiler interactions remain outside
that proof. In particular, the timing experiment uses initialized,
disjoint arrays. It cannot establish validity on arbitrary LLVM IR.

The [compiler tests](../tests/kernels/ordered_llvm.py) exercise a
reference without the pass, a transformed build and branch-instrumented
IR, including nonmultiples of 32. At the trial revision 94 negative
IR variants declined. Forcing acceptance on ambiguous rows exposed 32
errors. x86-64, x86-64-v3 and znver5 agreed with the integer oracle on
the tested panel with the guard active. These are three compiler targets
on the same physical CPU. The replay includes an empty case, 1,151 fast
paths, 68 size exclusions and 466 rejected speculations. Those counts
describe the deliberately adversarial panel.

## Excess precision with SSE2 disabled

With `-mno-sse2`, Clang 23.1.5 reports `FLT_EVAL_METHOD=0` but emits x87
instructions. Consider the three
summands `1, 2^−24, 2^−55`. The first addition with 1 is exact.
The next rounds away the last term in binary64. The resulting midpoint
narrows to 1. Extended precision can retain the third term and give
`0x3f800001`. The same happens to a sum of squares with inputs
`1, 2^−12, 2^−27`. Padding either row to 32 with zeros preserves the
discrepancy. For the mean, division by 32 merely moves it down five
binades.

Stock code gives the same excess-precision answers. The passes would replace
them with the strict ones, so their target assumption fails. The shared
[eligibility check](../llvm/OrderedTarget.h) requires explicit `+sse,+sse2`,
no contradictory settings and hardware floating point. Both C headers require
`__SSE2_MATH__` on x86. The [regression](../tests/kernels/ordered_target.py)
checks the passes under Clang and each header under Clang and GCC. The header
guard cannot detect a translation unit compiled for SSE2 and retargeted later.

This check was added after the timing. The [archive reader](../benchmarks/ordered_evidence.py)
pins the measured compiler. With the check, every timed object and both linked
timers rebuilt byte for byte. The [build rule](../benchmarks/ordered.mk) extracts
`.text.normalize_rows` **before linking**. That section has SHA-256
`d62f30d51852620a76ea4b4f7748f78775bef166a5f717fccd423f5aa6676b2a`.

After linking, the symbol is `loop_optimized`. Its 1,760 bytes differ from
the section only inside the four-byte displacement at offset `0x27`, where
the object has a PC-relative relocation for a constant. The
[linked check](../benchmarks/timed_code.py) verifies each library against its
archive and compares each function with its own digest.

| Library | SHA-256 of the linked function |
| --- | --- |
| [ordered](../benchmarks/evidence/ordered.tar.gz) | `a25610be3ea4f799f356e5405b4b9a3289468f8d5b59ac41262705e16a10b906` |
| [ordered-alt](../benchmarks/evidence/ordered-alt.tar.gz) | `31aea2007e9a48efd0157f886a29929028d271a29d2e84fd3d3faf0006b7b8b3` |

[Repeat the comparison](running.md#matching-timed-code) with the recorded
builds. The byte comparison alone cannot show which branches ran, prove the
referenced constant correct or transfer a result about a portable row loop
to either optimized image.

## A second use of the bound

A runtime that observes only the normalization scale can go further.
[observed_scale.h](../kernels/observed_scale.h) computes the rounded
double reciprocal of the width once for all rows. Replace the two
per-row double divisions by one multiplication and test a wider
interval around the product word `p`.

* If two finite nonnegative sums differ by at most `k` words, the
  serial quotient and the product of the other sum with the rounded
  reciprocal differ by at most `2k+1` words for integer widths through
  `2^53`. [MeanRank.words and sharp](../AsIf/Optimizations/MeanRank.lean)
  give the proof and examples attaining the bound at `k = 0, 1, 65535`
  for divisor 262145. These are examples on arbitrary input pairs.
  Attainability by two trees of the same squares remains open.
* Use `k = n−1` and clamp the endpoints to zero and infinity.
  At `n ≤ 2^27` their separation is at most `4n−2 < 2^29`. Over such
  an interval binary64 to binary32 conversion gives **at most two
  adjacent output words**. Consequently equality of a downstream
  function on the two endpoints is necessary and sufficient for its
  constancy over the entire interval, even for a nonmonotone function.
  This criterion is sufficient for the particular unknown serial sum.
* The strict width limit matters. Double words `3ff0000010000000`,
  `3ff0000020000000` and `3ff0000030000000` span exactly `2^29` steps
  and narrow to three consecutive float words starting at `3f800000`.
  [CastWindow](../AsIf/Optimizations/CastWindow.lean) proves the width
  bound, counterexample and resulting guard.

Here the observed function is float addition of epsilon, square root,
then reciprocal, rounding after each operation. The experiments use
positive epsilon and keep contraction disabled. The two scales can
agree despite different rounded means. A program that also stores
the mean cannot use this shortcut. The timing comparison separates
this implementation from the compiler transformation.

## Results and controls

Both [forward](../benchmarks/evidence/ordered.tar.gz) and
[reverse](../benchmarks/evidence/ordered-alt.tar.gz) link orders passed
the planned checks on z. Stock Clang 23.1.5 and preparation alone
produced identical 635-byte `normalize_rows` bodies. The GCC 16.2.0
body had 1,046 bytes. The plugin grew it from 635 to 1,760 bytes in
Clang. The latter has packed `vaddpd` and `vdivpd` plus the scalar
fallback. GCC vectorized some input work but kept a chain of scalar
additions. Both stock compilers vectorized output work. All use -O3,
-march=znver5, -ffp-contract=off, -fno-fast-math, -fno-math-errno and
no LTO. The ggml operator uses the installed Zen 4 dispatch binary.

Each entry gives the median paired baseline/plugin time ratio. Each
interval uses 10,000 paired bootstrap resamples of 30 blocks. Repeated
seeds for captured inputs vary trial order, leaving the data unchanged.

| Link order | Seed | First capture, stock Clang | 95% interval |
|---|---:|---:|---:|
| Forward | 11 | 6.212 | 6.155–6.229 |
| Forward | 29 | 5.772 | 5.723–5.833 |
| Forward | 47 | 5.706 | 5.692–5.759 |
| Reverse | 11 | 6.122 | 6.107–6.153 |
| Reverse | 29 | 6.079 | 6.067–6.120 |
| Reverse | 47 | 6.090 | 6.076–6.122 |

The secondary comparisons show the range across the six medians and the
outer limits of their separate intervals. Those limits have no joint
coverage. Values below 1 favor the baseline. The
[reader](../benchmarks/ordered_evidence.py) reports every comparison.

| Input | Baseline | Range | Range of per-cell intervals |
|---|---|---:|---:|
| First capture | GCC | 5.239–5.645 | 5.224–5.687 |
| First capture | ggml | 5.508–5.961 | 5.499–5.972 |
| First capture | Hand guard | 0.993–1.005 | 0.990–1.010 |
| First capture | 8-row tiles | 4.705–5.088 | 4.673–5.100 |
| Second capture | Stock Clang | 5.752–6.243 | 5.714–6.259 |
| One hot row of 2304 | Stock Clang | 8.877–9.126 | 8.873–9.133 |
| 128 × 32 | Stock Clang | 2.046–2.065 | 2.043–2.068 |
| 128 × 32 | 8-row tiles | 0.846–0.856 | 0.843–0.858 |
| 128 × 2304 | 8-row tiles | 1.471–1.488 | 1.461–1.495 |
| 131 × 2309 | Stock Clang | 5.823–5.974 | 5.683–6.173 |
| 40 MiB input | Stock Clang | 2.173–2.220 | 2.166–2.225 |
| 16 ambiguous rows in 128 | Stock Clang | 3.504–3.519 | 3.495–3.524 |
| 16 ambiguous rows in 128 | 8-row tiles | 0.861–0.871 | 0.859–0.875 |
| All ambiguous | Stock Clang | 0.923–0.924 | 0.921–0.924 |
| All ambiguous | GCC | 0.851–0.855 | 0.849–0.856 |
| All ambiguous | 8-row tiles | 0.173–0.174 | 0.172–0.174 |

On the special quarter-scaled ambiguous rows the scale-only kernel
was 7.790–7.911× as fast as the plugin and 1.565–1.687× as fast as
tiling. On the original ambiguous rows its ratio to the plugin was
0.999–1.001×. On the primary capture it ranged from 0.988 to 1.007×.
On the real inputs comparing scales gave no detectable benefit.

Two earlier forward trials were excluded by the 80 ms CPU accounting
limit. See [rejected runs](../benchmarks/ordered-exclusions.md).
No session or seed was selected by speed. The development captures
also served as timing inputs. This measures the operator alone, with no
model inference or scheduling in the timer.

## Prior art and next questions

[Brisebarre, Muller and Raina](https://perso.ens-lyon.fr/jean-michel.muller/DivIEEETC-aug04.pdf)
study accelerating division by a known divisor. Here the reciprocal
product may be inexact even as an approximation to the **rounded**
quotient. Its only role is to identify a small set of possible narrowed
outputs. [Prior summation and refinement methods](ordered-mean.md#prior-work-and-open-questions)
are relevant to the guard. Within one binade the distance bound is a
corollary of Rump's lemmas. The argument across binades and the compiler
transformation were not found elsewhere. Their priority is unresolved.

The mixed case suggests collecting rejected rows for an ordered tiled
pass. Keeping their addresses costs storage and may delay writes.
A compiler would need to show that later reads cannot observe that
delay. A runtime with known disjoint arrays is a better place to test
this idea first.
