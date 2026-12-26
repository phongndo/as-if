# Independent binary32 audit

[Run the checks](running.md#independent-math-reference) · [Counterexamples](review.md) · [The functions](math-core-cr.md)

## Current status

The scalar functions this audit first examined were wrong on some inputs.
They were repaired. The sections below record each failure at the revision
where it was found.

| Statement | Evidence |
|---|---|
| Each of the 100 scalar functions matches this audit's interval oracle on all 2³² inputs | One [ledger per function](../tests/oracle/evidence/full/index.tsv), each for a recorded binary. `make oracle-coverage` checks the ledgers and names any that a source change makes stale. |
| 36 of them also match CORE-MATH, a separate correctly rounded library, on all 2³² inputs | [The comparison](../tests/oracle/core_math.py), run on 2026-12-21 against commit `df4d068f` with no mismatch ([log](../tests/oracle/evidence/core-math.txt)). |
| The other 64 also match a second reference on all 2³² inputs | [A sweep](../tests/oracle/evidence/second-full.json) against [other formulas](../tests/oracle/second.h) and approximations, written in this project. See [below](#a-second-reference-for-the-other-64-functions). |
| AVX-512 lanes matched the scalar reference on all 2³² words in one layout | [One build on Zen 5](../tests/oracle/evidence/avx512-full.json) with Clang 23.1.5. |
| The Arm scalar, Metal and CUDA digests matched the x86 scalar digests. Each NEON lane also matched its Arm scalar reference | [One build per target](../tests/oracle/evidence/ports-full.json) on an Apple M5 Pro and a Tesla T4. The CUDA run compiled the scalar header. It excludes the older eight-function implementation. |

These are nearest-even comparisons. The [source proofs](math-core-lean.md)
and [linked-image proofs](machine-code.md#binary32-functions) have separate
assumptions. To repeat the external comparison, use a clean CORE-MATH
checkout at `df4d068f2408344133a0963b08b80ef6b0752fd2` and run
`python3 -B tests/oracle/core_math.py PATH`. The runner reports the revision
and first plants a wrong result. The [comparator](../tests/oracle/core_math.c)
compares NaNs by class and counts signaling candidate outputs separately.

### What the vector and device sweeps observe

The [AVX-512 driver](../tests/oracle/vector_sweep.c) groups consecutive
encodings into vectors of 16. It requires identical non-NaN words or two
quiet NaNs. The [controls](../tests/oracle/vector_controls.py) include
two identical signaling NaNs. The [NEON driver](../tests/oracle/neon_sweep.c)
uses groups of four. Both drivers now reject two identical signaling
NaNs. Earlier versions accepted that pair by raw equality. The
[control](../tests/oracle/neon_sweep.c) injects `7f800001` on both
paths at the same input, and requires one reported error. Each input
occupies one lane in these sweeps. Other placements need separate tests.

The NEON driver hashes the **Arm scalar** results and compares each vector
lane directly with those results. Across processors the check compares one
64-bit sum per function over all 2³² input and output pairs, grouping quiet
NaNs. In this series Metal and CUDA supply only that sum. Compensating
errors can preserve it.

The [word experiment](nan-messages.md) compares actual results on the
device host. It places each input in every NEON lane, checks each Metal
output directly and distinguishes two quiet NaNs by sign and payload.
For CUDA its all-word comparisons cover `logf` and `sinf`. The other
functions get all NaN inputs. The difference between an input NaN and
a domain error changes the smallest message that can recover a CPU word.

`python3 -B tests/oracle/ports_record.py` checks the four archived targets
and their source identities without running a device. The [reader](../tests/oracle/ports_record.py)
recomputes the contribution of each replaced word. It checks both
vector-only controls against the unchanged scalar digest, and checks
the recorded coefficient faults separately. The [run guide](running.md#independent-math-reference)
explains how to build a new record, starting with x86. A changed command,
missing comparison, altered source or omitted control invalidates the
complete record.

### A second reference for the other 64 functions

If an interval formula has a mistake, can we see it with a different
calculation? [The second reference](../tests/oracle/second.h) uses
other identities, including a differentiated Spouge approximation
for the polygammas and a corrected trapezoidal sum for the normal tail.
It shares the [special-value conventions](../tests/oracle/domain.h)
and some underlying MPFR operations with the interval reference. Both
references were written here.

The [sweep](../tests/oracle/evidence/second-full.json) compared every
binary32 input at revision `34a6db4e02a3a53c7d5b50324350f4013247c9ac`
on a Ryzen 9 9950X with Clang 23.1.5. At round-to-nearest, ties to even,
the [driver](../tests/oracle/second.cpp) checks the full word, including
the sign of zero. For a NaN it requires a quiet NaN and ignores sign and
payload. Every comparison ended on exactly one of the following paths.

| Last check | Comparisons | How a word is accepted |
| --- | ---: | --- |
| Interpolation | 179,100,120,420 | Both ends of the widened polynomial value round to the candidate |
| NaN block | 44,791,210,400 | Input NaN or a block classified as outside the domain |
| Extreme block | 42,488,643,232 | All sample values have the same sign and are far beyond overflow or underflow. Check the predicted infinity or zero |
| Bessel tail | 5,284,815,768 | At magnitudes from $2^{23}$, check both ends of a widened phase approximation. Integer reduction is exact relative to a truncated table |
| Special case | 2,675,966,970 | An individual rule for this input, including integer arguments and poles |
| Formula | 537,150,154 | Evaluate a single input. This includes GMP integer arithmetic with a sticky bit, analytic shortcuts and MPFR calculations |
| **Total** | **274,877,906,944** | **No mismatches, unresolved comparisons or signaling results** |

For each interpolated block, fit through 14 words and check four **other**
words from that block.
A poor fit splits the block down to a minimum of 32 words. At the
smallest size, three of the previous check points coincided with fit
points. The new code requires distinct positions at each size.
The 439,787,628 evaluations at fit and check points include attempts
that led to a split. They do not add to the comparison count.
The scalar fallback starts with a precision parameter of 160 bits,
doubling up to 5,120 when its margin leaves two possible roundings.
The old scalar counter also included special cases. It could not
measure the number of results decided by MPFR alone.

**How large are the margins?** On the same 20,000 distinct words per
function, compare each nonspecial result with the formula at a precision
parameter of 1,024 bits. Check the first successful block size at that
word. The largest observed absolute errors as fractions of the widening
radius were

| Approximation | Sample count | Largest fraction | Function and input word |
| --- | ---: | ---: | --- |
| Polynomial | 834,854 | 0.128493 | `sincf 4546efba` |
| Bessel tail | 24,248 | 0.007742 | `j1f cf200684` |

The other sample cases were 221,742 special, 197,130 extreme and
2,026 for which no block qualified. The [archive](../tests/oracle/evidence/second-full.json)
gives each maximum in hexadecimal with the least input attaining it.
The sample is distinct internally. A sample word can also be a fit
point. The four held-out checks belong to each block, independently
of this sampling procedure. Neither test establishes a bound at the
remaining points.

The diagnostic `precision_delta` compares two evaluations of the same
formula. It is zero for `softsignf 80008021` even though both use the
same inexact value. A tail clamp in `sinh_over_xf` can also survive a
change in precision. [Replay the first example](review.md#arithmetic)
using rational arithmetic.

**Can we check a result without that approximation?** For six functions,
[exact integer signs at the neighboring cuts](algebraic-midpoints.md)
give a separate check on every regular argument. This covers 21,374,173,173
of the comparisons above, with two exact ties. The integer check also runs
when the polynomial would accept the answer. Elsewhere, exhaustive agreement
is with the empirical reference described here.

**How do we know the comparisons ran?** [A skipped block](review.md#a-skipped-block-can-look-like-a-correct-comparison)
used to be able to hide a bad answer. The driver now checks the order
of candidate calls and comparisons, rejects unwritten verdicts and
records each completed block once. The [reader](../tests/oracle/second_record.py)
checks the totals against [domain counts](../tests/oracle/second_domain.py)
and the candidate's per-interval sums against the [word audit](scalar-words.md).
Sums can hide compensating changes. They supplement the live comparisons.

`make oracle-second` runs 117,496 corpus cases and plants 1,521 errors,
one per run. It checks the reported location, the changed value and
that no other mismatch was reported. [Fifteen additional controls](../tests/oracle/second_run.py)
exercise missing work, duplicate work, invalid margins, malformed input
records and signaling NaNs. The [run guide](running.md#second-reference) separates this
short test from the full acquisition and offline review.

## CLM-025. Correct rounding on the inherited scalar implementation

**Refuted.** The scalar header at `75a79f767b7779d53a85dfc01bfbd352a951f669`
(SHA-256 `2722a27af521a4303543d713500f36e14fd9b30cc96f1b07095e1ec3c7b2a8c1`)
fails on finite arguments. Examples below use raw binary32 words. These
are numerical discrepancies even if a GPU agrees with the host result.

| Function | Input | Inherited | RNE | What went wrong |
|---|---|---|---|---|
| J₁ | 00000003 | 00000002 | 00000001 | Halving rounded the exact midpoint, dropping the negative cubic term. |
| Trigamma | 500005a7 | 2efff4b2 | 2efff4b3 | The first term 1/x misses a positive correction. |
| log Φ | cb000800 | d6001000 | d6001001 | The rounded square loses which side of a midpoint the log tail occupies. |
| log Φ | df800000 | ff800000 | ff000000 | Overflow was tested against the scale for x², before accounting for the factor ½. |
| expm1(x)/x | c1ffffff | 3d000001 | 3d000000 | Replacing expm1(x) with −1 changes a near-midpoint quotient. |
| log erfc | 4b000800 | d6801000 | d6801001 | Same omitted logarithmic correction at a square midpoint. |
| exp(x) E₁(x) | 4c0005a9 | 32fff4af | 32fff4ae | The leading reciprocal omits a negative correction. |
| Dawson | 4680057b | 37fff50a | 37fff50b | The leading half reciprocal omits a positive correction. |

On z with Clang 23.1.5, [these flags](../tests/oracle/targets.mk), FLINT
3.6.0 and MPFR 4.2.2, the [retained output](../tests/oracle/evidence/75a79f76.txt)
records 51 mismatches, zero unresolved, 4,911 refinements on 181,510
function/input pairs (input SHA-256
`67dbe84a5974c4c8e49710cd0b74a4b9192f672692dc937b4fadf37217e38096`).
Increasing the deterministic sample to 8,192 words per function gave 76
mismatches in the same seven functions out of 997,508 distinct pairs,
zero unresolved (input SHA-256
`288a43d55dcd15ae7994141d404761e8c527f1aafc66f56bb03b6ce3ad32705a`).
Selection is adversarial and includes discovered witnesses. Neither
ratio estimates a probability. This sample left the other functions of
the inherited revision unresolved over the full domain. The
[full scalar sweeps](#full-scalar-sweeps-on-z) concern later builds.

### What the oracle measures

[Independent formulas](../tests/oracle/reference.h) use Arb real balls.
The candidate is a separate C translation unit with LTO disabled. No
candidate result, double prefilter, polynomial, Bloom mask or stored
correction supplies a reference value. The manifest names the functions.
[The corpus](../tests/oracle/cases.py) takes keys from the header, adds
neighbors and sign flips, probes every binary exponent and includes both
kinds of NaNs, zeros and infinities. The test compares signed result bits,
accepts any NaN for a NaN result and reports signaling outputs separately.
Flags, payload preservation, traps and errno are outside this test.

[The driver](../tests/oracle/check.cpp) starts at 96 bits and doubles up to
3,072. It obtains [outward endpoints](https://flintlib.org/doc/arb/arb_get_interval_arf.html)
and rounds each directly with [MPFR](https://www.mpfr.org/mpfr-current/mpfr.html#Conversion-Functions).
Monotonicity of nearest-even rounding makes identical endpoint words
sufficient. Disagreement or an indeterminate ball at the cap fails the
run as unresolved. This trusts the libraries, formula transcription and
[explicit domain conventions](../tests/oracle/domain.h), including poles,
zero signs and some analytically bounded tails. The oracle is independent
of the implementation but is not a formal proof. For SELU the constants
solve the standard normal moment equations. For tanh GELU the cubic
coefficient is exactly 44715/1000000. The sinc argument is in half turns.

### Embedded data

[The table test](../tests/oracle/tables.py) checked all 2,691 stored keys and
values in 92 `ASIF_HARD_*` arrays. Every stored value matched both the
oracle and the scalar output at its key. Disabling all those lookups
changed 2,682 outputs. Five log1p, one exp10, one erfc and two gamma keys
still matched on this build. This does not establish redundancy on other
backends. These pairs alone require 21,528 bytes in the source layout,
before Bloom masks, other arrays, immediate constants or scalar branches.
Physical object size depends on optimization. Historical “0 B extra LUTs”
figures exclude at least these corrections. The acospif immediate and
scaled K Bessel mantissa branches are also probed by the corpus.

## Which compositions actually double round?

The following results distinguish rounding the exact mathematical value
to binary64 then binary32 from evaluating several binary64 operations.
The first test requires agreement of both enclosure endpoints at each
precision. [The graph test](../tests/oracle/orders.c) uses MPFR with
53-bit significands and RNE at each operation, including transcendentals.
All intermediates in these graphs are normal. This describes specified
orders, independent of any particular host libm.

| Function and input | Direct RNE32 | RNE32 after RNE64 | Binary64 graph observations |
|---|---|---|---|
| Softplus 39ea41d0 | 3f3180bd | 3f3180bc | log1p(exp(x)) fails, log(1+exp(x)) succeeds here. |
| LogSigmoid b9ea41d0 | bf3180bd | bf3180bc | −log1p(exp(−x)) fails, log(1/(1+exp(−x))) succeeds here. |
| Mish b3a00000 | b33fffff | b33fffff | With e=exp(x), w=e·(e+2), x·(w/(w+2)) fails, (x·w)/(w+2) succeeds. Both tanh graphs succeed. |
| Φ 33a06c99 | 3f000001 | 3f000000 | Both erfc(−z)/2 and (1+erf(z))/2 fail for z=x/√2. |
| Φ b3206c99 | 3effffff | 3f000000 | Both fail again. |

**Mish is an evaluation-order counterexample.** Its correctly rounded
binary64 value is −0x1.7ffffefffffffp−25, one binary64 step toward zero
from the binary32 midpoint −0x1.7fffffp−25. Rounding the ratio first
loses that step. A different graph succeeding once gives no general
accuracy guarantee. In particular log(1+exp(x)) loses small tails by
cancellation when 1+exp(x) rounds to 1.

At `75a79f76` the Lean witnesses compared supplied integers, and the
plateau theorem used an artificial step function. The
[replacement proofs](../AsIf/Optimizations/SoftplusCompare.lean)
derive both formats' results for the first three rows using
[expressions in exponentials](../AsIf/Optimizations/ExpExpr.lean).
For Mish the proof also derives the rounded exponential, widens the
input exactly and checks both rational evaluation graphs with IEEE
nearest-even operations. The graphs differ by one binary64 step here.
The [Gaussian proofs](gaussian-rounding.md) now cover the two CDF rows as well.

Each expression denotes a sequence of exact rationals. A strict
comparison exhibits a common positive gap separating every sufficiently
late pair of terms. The checker proves interval containment by induction
on the expression, requiring positive lower bounds for reciprocals.
Subtraction of nonnegative quantities truncates at zero, so formulas
such as exp(−|x|) use reciprocals and the sign is handled explicitly.
[The rounding property](../AsIf/Optimizations/ActivationBoundary.lean)
requires separation at every grid midpoint, with exponential thresholds
for log magnitudes. The analytic specifications use Euler's exponential
and the rational expression for Mish. They do not derive that identity
from an independently defined hyperbolic tangent. These are proofs about
exact functions, with no claim about how the C expressions lower.

## Replaying expected words on physical hardware

The [vector consumer](../tests/oracle/vectors.h) reads a stream of input
and expected words. The producer computes the expected column without
calling a candidate. The [SIMD driver](../tests/oracle/simd.c) exercises
mixed lanes, including scalar fallbacks. The [Metal driver](../tests/oracle/metal.m)
dispatches `k_math_core_eval` and checks command completion before reading
results. Reference words remain on the host. Signed zeros count, NaN
payloads do not. A missing function, truncated stream or bad final count
fails the run. Check file integrity separately by SHA-256.

With the inherited kernels, each of the following gave exactly the
[51 scalar discrepancies](../tests/oracle/evidence/75a79f76.txt) in the
same 181,510 cases. No path returned a signaling NaN. This agreement
does not count as independent confirmation of a kernel's mathematics.

* Ryzen 9 9950X, Clang 23.1.5, scalar and AVX-512 (`-march=x86-64-v4`).
* Apple M5 Pro, macOS 27.2.1, Apple Clang 21.0.0, scalar and NEON
  (`-mcpu=native`), and the physical M5 Pro GPU with Metal safe mode
  and precise functions. See [the driver script](../tests/oracle/check-apple.sh).

The reference stream SHA-256 was
`5fe41f669f741924705bf8e80ecbe2cb85a313a39814e7777db6dd3445838f48`.
For the AVX-512 and three Apple runs, removing the identifying first
line from the logs yielded SHA-256
`29b447d6a6c43875f00b7dcac84501754144372894dda1662b8b9d3bf88eeccc`.
The first four fields of each mismatch line matched the scalar log
directly. The M5 Pro CPU also reproduced every failure count in the
[seven tail sweeps](math-tails.md) with Apple Clang at
`-std=c11 -O2 -fno-fast-math -ffp-contract=off -fno-lto`.

## Replay after the tail corrections

At `adaa2ebb` the same reference file gave 0 discrepancies and 0
signaling outputs on each of the five paths. The two CPUs also
agreed with all the integer [tail checks](math-tails.md). These are
separate checks. The GPU has no full tail census here. The tested
source SHA-256 values were
`2a0c5a2a3bf183edd76188ab356eb983ef8d09e8c75eef7c8669ce973c083a65`
(C) and `2910ad25d959c829f6165464b3c97a5f7924f7d7b536a85cb6ec159721f7e2d1`
(Metal).

GCC 16.2.0 and Clang 23.1.5 on z also passed that file in scalar and
AVX-512 modes at `-O3`. Clang at `-O1 -g -fsanitize=undefined,float-cast-overflow -fno-sanitize-recover=all`
reported no errors in either mode.
The original run left signed overflow unchecked. Nix's Clang passes `-fwrapv`,
which [hides it from UBSan](compiler-audit.md).
Common command for these checks
(replace the compiler, optimization and optional `-DSCALAR` as needed)

```sh
gcc -std=c11 -ffp-contract=off -fno-fast-math -fno-lto -march=x86-64-v4 \
  -O3 -DSCALAR tests/oracle/simd.c -lm -o build/cross
./build/cross <build/oracle.vectors
```

### An exact midpoint in the reference computation

At `e3ca7ea7`, `build/oracle exp2m1f 41c80000` and
`build/oracle exp2m1f c1c80000` both exit nonzero as unresolved at
3072 bits. These inputs are ±25. Increasing the precision of
`expm1(x log 2)` does not force an enclosure to lie on one side of a
tie. The values are 2²⁵ − 1, halfway between 2²⁵ − 2 and 2²⁵, and
−1 + 2⁻²⁵, halfway between −1 and −1 + 2⁻²⁴. Both round to the even
endpoint, respectively 0x4c000000 and 0xbf800000. The candidate already
returned those words. The reference needs an exact evaluation at these
arguments.

The first repair evaluated 2ˣ − 1 directly for integral |x| ≤ 53.
For x = ±n, n > 0, its magnitude has n consecutive ones in binary,
so the subtraction is exact in binary64. The two original commands
now return the expected words. Adding ±25 and their neighbors to the
default corpus gives 181,516 pairs with SHA-256
`9ca1aa09f09888486b9ba80ca8a4757561f86bbe6477399f7fb44ca43853eb8e`
and zero mismatches or unresolved cases on z. Use the earlier corpus
at `adaa2ebb` to replay the original hashes.

### A resolved word hidden by a diagnostic

At `466f3c73`, the single-word trace incorrectly reported an unresolved
FP32 result on each row below. In range mode the same binary settled
the result at 96 bits. The trace also tried to settle the intermediate
binary64 value for comparison. Each exact value is a binary64 midpoint,
and the two adjacent doubles round to the same binary32 word.

| Function | Input bits | Exact value | Direct and via binary64 |
|---|---|---|---|
| exp2m1f | 42580000 | 2⁵⁴ − 1 | 5a800000 |
| exp2m1f | c2580000 | 2⁻⁵⁴ − 1 | bf800000 |
| exp2f | c4866000 | 2⁻¹⁰⁷⁵ | 00000000 |
| exp10f | 41b80000 | 10²³ | 65a96816 |
| exp10m1f | 41800000 | 10¹⁶ − 1 | 5a0e1bca |

The [trace](../tests/oracle/check.cpp) retains settled FP32 decisions
even if refinement cannot decide the binary64 intermediate. Monotonicity
also suffices for the composed rounding when both rounded endpoints
agree after narrowing. The [reference](../tests/oracle/reference.h)
uses exact powers for bounded integer inputs. The minus-one cases
need at most 96 bits there. A control build deliberately uses logarithms
to reproduce the straddling enclosures. It must report all five
intermediates as unresolved while returning the correct FP32 words.
The [independent checks](../tests/oracle/trace_midpoints.py) use rational
arithmetic to verify midpoint, parity and rounding, and test both zeros
from positive-zero inputs to the minus-one functions. The first version of
the integer checker gave 0.25 at exact zero by deriving an exponent
from a zero significand. Zero now has its own case and a regression.
The diagnostic defect had no effect on the exhaustive range driver.

### A tail bound that does not refine

At `5b6588f7`, `build/oracle logndtrf c4800000 c5000000` checks the
negative binade with magnitudes from 1024 up to 2048. It leaves 39
of 8,388,608 inputs unresolved, first 0xc481d7e3. The bounds from one
integration by parts have a fixed analytic width. Computing those same
bounds to 3,072 bits cannot always select one binary32 rounding cell.

When the first 96-bit enclosure is inconclusive the oracle now
switches to log(erfc(−x/√2)/2) with unbounded exponent arithmetic in
Arb. On replay all 39 inputs resolved, zero mismatched. At the first
word the new 192-bit enclosure rounds to 0xc903b710.

## Full scalar sweeps on z

The [coverage index](../tests/oracle/evidence/full/index.tsv) names
each function with a completed sweep, the revision of the tested
oracle and candidate sources, the binary SHA-256 and the SHA-256 of
the canonical uncompressed ledger. Each compressed ledger contains
512 disjoint half-open ranges of 2²³ raw input words, a command, binary
identity and checked output counts for every range. No sampled result
enters this index. The [replay instructions](running.md) use the same
14-process driver as the original runs. The first driver revision is
`ee1b7198`. The executable for the first four functions was built
from `adaa2ebb` with Clang 23.1.5, FLINT 3.6.0 and MPFR 4.2.2.
The target is the x86-64 C scalar kernel under strict arithmetic
at `-O2 -mfma -ffp-contract=off -fno-fast-math -fno-lto`.

All 100 names now have an individual full-domain record across nine
source revisions. The final addition, `k1ef` at `958441d8`, used
Arb's scaled K₁ directly on finite positive inputs. The reference
assigns +∞ to both zeros, +0 to +∞ and NaN to negatives and NaNs.
All 512 shards passed without refinement or signaling outputs.
Rechecking the compressed ledger reproduced the live summary.
The index alone cannot transfer any of these results between builds.

**Independently verified by exhaustive comparison under that contract**
for Softplus, LogSigmoid, Mish and the normal CDF. Each had zero
mismatches, zero unresolved references, zero signaling outputs and no
96-bit first passes requiring refinement. This includes ±0, infinities
and every NaN encoding as *inputs*. NaN outputs are compared by class.
The checks do not establish exception behavior, other rounding modes,
payloads, compiler flags, SIMD, GPU code or proof of the real formulas.
In particular the binary64 counterexamples concern different programs.

The same exhaustive scalar comparison at `961119af` also passed for
`exprelf`, `logerfcf`, `sigmoidf` and `exp2m1f`. The last function
includes the two exact ties above. The [ledgers](../tests/oracle/evidence/full)
record refinement counts, including over a billion inputs for `logerfcf`.
Refinement is work done by the reference, not a candidate failure.

`make oracle-coverage` reads the index and all ledgers, reconstructs
the partition, checks counts, identities and checksums, and rejects
missing or unindexed ledgers. This is a consistency check on archived
evidence. A new execution still requires the numerical oracle.

At `a8f1ce5d`, the [negative controls](../tests/oracle/test_sweep.py)
showed that removing both an archive and its index entry or substituting
a fabricated source revision could pass. A binary path supplied during
archive inspection was ignored. Ambiguous JSON could also map to the
same interpreted values, including a duplicate schema key. The reader
now checks the reviewed index digest and the function inventory, binds
an explicitly supplied executable by its bytes and requires canonical
uncompressed records. The driver rejects diagnostics on standard error
even after a zero exit. Compression metadata is outside the identity.

At `961119af` a full sweep found that changing unconditionally to
the composite expression in the refinement step was insufficient.
`build/oracle logndtrf d8800800` exits unresolved at 3,072 bits. In
contrast the analytic bracket at `5b6588f7` resolves this case at 192
bits to 0xf1001001. The direct correctly rounded binary64 result is
−0x1.002001p+99, narrowing to 0xf1001000, another double rounding.
This failed run is excluded from the coverage index.

For a = −x ≥ 1024 the revised refinement retains the first Mills
bracket and tightens its analytic width. Substituting t = a(u−a)
in the tail integral gives

```text
a Φ(−a) / φ(a) = ∫₀^∞ exp(−t) exp(−t²/(2a²)) dt.
```

Taylor's formula for exp(−v) at zero bounds the second factor above
by the even partial sum and below by the preceding odd sum for v ≥ 0.
Integrating each term against exp(−t) uses the moment (2k)! and gives
terms with ratio −(2k−1)/a². At refinement precisions 192 through
3072 bits the even degrees are 4, 8, 16, 32 and 64. The logarithm
is applied to the enclosure before adding log φ(a) − log a. This
does not require convergence of an infinite asymptotic series. The
direct expression remains in use at smaller magnitudes.

Replaying `c4800000 c5000000` and `d8800000 d9000000` separately
resolved all words with zero mismatches and respectively 39 and 848
refinements. Neither partition alone is a full sweep.

The subsequent full `logndtrf` sweep at `b9a4ae7f` passed all 2³²
inputs with 12,761 refinements and zero unresolved points. Its
[ledger](../tests/oracle/evidence/full/logndtrf.gz) is separate from
the failed attempt above. It covers the scalar function with the
large-negative-argument correction, under the stated x86 flags.

### Do the results transfer to one candidate build?

Yes for these scalar value comparisons, on z with the stated flags.
Starting at `1f06429c`, the [rebuild](../tests/oracle/revisions.py)
reproduced the exact bytes of all nine archived oracle programs and
the combined build from `be97eb62`. The [build manifest](../tests/oracle/evidence/revisions/builds.json)
identifies six distinct candidate objects. For each function, link
the object used by its own ledger, after renaming its external entry
point, beside the `be97eb62` candidate. The dispatch list was unchanged.
Only `erfcinvf` already used the same object and is a self-comparison.
The archived source differences include changes to a shared scaling
helper, so source names alone would not suffice.

The [driver](../tests/oracle/compare.c) calls both through separate
translation units and compares the two returned words for each input.
The x86-64 loop contains two calls, integer moves from the floating
point registers, a compare and a conditional branch. On the 9950X
all 100 × 2³² comparisons passed, including zero signs and NaN
encodings. Each [record](../tests/oracle/evidence/revisions/results.gz)
covers 2²⁶ consecutive words. The output sum is diagnostic only.
A second read of the 6,400 shard files regenerated the archive.
[Commands](running.md#compare-scalar-builds) cover both new execution
and archived verification. Ordinary CI checks the partition, reviewed
digests and source chain. Corrupting an output sum and resealing its
local checksum still fails the complete archive check.

The [cube-root correction](math-core-cr.md#the-cube-root-shift) changed
the source since `be97eb62`. The [historical reader](../tools/math32_history.py)
recovers that earlier header and verifies its hash. A
[separate test](../tests/oracle/cbrt_shift.py) compiles the corrected
header with the original flags and requires the same object hash.
It also reproduces the negative signed shift with a sanitizer on the old
source. A perfect score for one compiled binary can coexist with a
source defect.

This differential transfers the earlier comparisons, including their
reference limitations. It cannot establish a stronger NaN specification
or resolve a shared oracle error. It does not replay every historical
reference algorithm with the current checker's code. The comparison
assumes the same floating-point environment, ABI and linked functions
between the oracle and comparator runs. It excludes flags and errno,
other compilations and vector paths.

## Five missed natural-logarithm boundaries

**Refuted** on the original `logf` implementation. The
[scan at b9a4ae7f](../tests/oracle/evidence/logf-b9a4ae7f.txt.gz)
used the unmodified log kernel, binary
`50b70a8c0ab5759cd926b6c96fdf616eea885c7a3bd125d523cf44206516d03d`
and the [same range convention](exp2-rounding.md#evidence-and-replay).
The scan of all 2³² inputs produced five disagreements with 96-bit
Arb enclosures and no unresolved cases. Replay `build/oracle logf 0 100000000`
at that revision or use any individual word below. Both the targeted
scalar and SIMD runs on Ryzen 9950X and M5 Pro and the Metal run on M5
Pro produced the inherited word in each row. The binary64 values are
independently rounded [by MPFR](../tests/oracle/orders.c).

| Input | Rounded binary64 | Inherited and via binary64 | Direct binary32 | System logf on z |
|---|---|---|---|---|
| `3c413d3a` | `-0x1.1c2b1fp+2` | `c08e1590` | `c08e158f` | `c08e158f` |
| `41178feb` | `0x1.1fcbcfp+1` | `400fe5e8` | `400fe5e7` | `400fe5e8` |
| `4c5d65a5` | `0x1.1e0695p+4` | `418f034a` | `418f034b` | `418f034a` |
| `65d890d3` | `0x1.a9a3f1p+5` | `4254d1f8` | `4254d1f9` | `4254d1f9` |
| `6f31a8ec` | `0x1.08b511p+6` | `42845a88` | `42845a89` | `42845a89` |

The intermediate binary64 value is a binary32 midpoint in each case.
The stored exceptions missed all five. [CORE-MATH logf](https://gitlab.inria.fr/core-math/core-math/-/blob/df4d068f2408344133a0963b08b80ef6b0752fd2/src/binary32/log/logf.c)
got all five right with its refinement path on z (Clang 23.1.5,
`-O2 -std=c11 -fno-fast-math -ffp-contract=off -fno-builtin-log -fno-builtin-logf -mfma`).
The system binary64 library followed by a cast missed all five.
These selected cases cannot be used to estimate library-wide error rates.

The repair adds the five direct results to the scalar and Metal tables
and regenerates both membership filters. The SIMD dispatches use those
filters to enter the scalar fallback. The fixed corpus exercises all
five in mixed lanes. The 181,558-case rerun (input SHA-256
`5fa2696bbda6290a503f09776e831cf181b33a6185b817475d79b4d57457642c`)
passed on AVX-512. The scan above concerns the code before this correction.

[The filter audit](../tests/oracle/filters.py) recomputes both hash
masks from integer keys with modulo-2³² arithmetic. `make oracle-filters`
checks the masks, contents and declared array lengths for all 92 scalar
and Metal dictionaries and the six generated CUDA dictionaries. It also
compares the three explicit JAX dictionaries. Restoring the old exp2
mask or changing a Metal output word is detected independently of
runtime coverage. These checks establish agreement of the stored data.
Control flow can still skip a lookup. `make oracle-tables` checks the
returned word and separately disables dictionary matches to assess
necessity. Neither check counts inline branches as dictionary entries.

The same `logf` repair rerun also passed all 181,558 cases for scalar,
NEON and Metal on the M5 Pro. Separately, the
[log1p ledger](../tests/oracle/evidence/full/log1pf.gz) records a
full-domain scalar pass on z at `4b93645a`.

[LogBoundary.double_rounding](../AsIf/Optimizations/LogBoundary.lean)
derives the direct result, intermediate binary64 word and narrowed
word for each row. These kernel-checked proofs do not import the Arb
or MPFR results. The specification uses the inverse of the positive
exponential and the reciprocal for arguments below one. For each
format the theorem states strict separation at *every* midpoint.
No tie rule for the logarithm is needed here. The last conversion
uses the project's nearest-even binary64 narrowing.

[ExpCut](../AsIf/Optimizations/ExpCut.lean) uses Euler's
[limit definition](https://users.math.msu.edu/users/hensh/courses/320/summer15/handouts/Exponential_Function-2up.pdf)
on the subsequence N = 2^k. At t ≥ 0 the lower sequence
(1 + t/N)^N increases. The upper sequence (1 − t/N)^−N decreases
once N > t. The proof bounds every lower term by each valid upper
term. The strict upper comparison requires a common rational bound
strictly below the tested threshold. This excludes equality at the
limit. The checker uses outward integer repeated squaring, so the
precision and iteration count affect success but cannot justify a
false comparison. This is a rational-cut specification of the limit.
A connection to a real analysis library, evaluation of the C code
and compiler preservation are separate obligations.

## A missed sine midpoint

**Refuted** for the original scalar header, including a targeted
rebuild from `75a79f76`. The
[full sinf scan](../tests/oracle/evidence/sinf-4b93645a.txt.gz)
at `4b93645a` used binary
`437246b23f2c0fe3b4354266d3167a34ed9887684c3a134f5f0917ece620f2b2`
and the [exp2 range convention](exp2-rounding.md#evidence-and-replay).
Across all 2³² inputs these are the only differences. Replay
`build/oracle sinf 46199998` and `build/oracle sinf c6199998` at
that revision. There were no unresolved inputs.

| Input | Binary64 rounding | Inherited and via binary64 | Direct binary32 |
|---|---|---|---|
| `46199998` | `-0x1.63f4bbp-2` | `beb1fa5e` | `beb1fa5d` |
| `c6199998` | `0x1.63f4bbp-2` | `3eb1fa5e` | `3eb1fa5d` |

Arb bounds give a magnitude strictly between
0.347613260149955729948638715 and 0.347613260149955729948638716.
In both rows the intermediate binary64 word is exactly a binary32
midpoint. The same two wrong outputs reproduced on the M5 Pro
CPU and GPU, in AVX-512 and NEON mixed lanes, and with both
`sinf` and narrowed `sin` in the system libm on z.
[CORE-MATH sinf](https://gitlab.inria.fr/core-math/core-math/-/blob/df4d068f2408344133a0963b08b80ef6b0752fd2/src/binary32/sin/sinf.c)
returned both direct results with Clang 23.1.5 and
`-O2 -std=c11 -fno-fast-math -ffp-contract=off -fno-builtin-sin -fno-builtin-sinf -mfma`.
Agreement with a binary64 proxy can hide the error even if the
library is perfectly rounded to binary64.

## Two missed cosine midpoints

**Refuted** under the same conditions, with
[all four discrepant words](../tests/oracle/evidence/cosf-4b93645a.txt.gz)
out of 2³² checked. No input was unresolved. Use `cosf` in the sine
replay above. All four were also reproduced against the inherited
header, in both SIMD paths, and on M5 Pro CPU and Metal.

| Inputs | Binary64 rounding | Inherited and via binary64 | Direct binary32 |
|---|---|---|---|
| `5f18b878`, `df18b878` | `0x1.fe2977p-1` | `3f7f14bc` | `3f7f14bb` |
| `6115cb11`, `e115cb11` | `0x1.f0285dp-1` | `3f78142e` | `3f78142f` |

The first exact result lies below its midpoint, the second above.
[MPFR at 24 and 53 bits](../tests/oracle/orders.c) independently
confirms both signs in both rows. The system `cosf` on z agreed with
the first inherited pair and the second direct pair. The narrowed
system `cos` missed all four.
[CORE-MATH cosf](https://gitlab.inria.fr/core-math/core-math/-/blob/df4d068f2408344133a0963b08b80ef6b0752fd2/src/binary32/cos/cosf.c)
returned all four direct results with the preceding compiler flags
substituting `cos` and `cosf` in the builtin exclusions.

The repair stores three results for positive arguments, preserving
odd sine and even cosine by indexing on the input magnitude. Both
filters per function are regenerated. The scalar and CUDA legacy
checks use explicit MPFR exceptions for these two functions, as for
exp2. They remain differential checks against library proxies. The
independent corpus after repair (input SHA-256
`5e73744e0fc07676acc72545978c74efaf99cb450295cefd45237c47dfd74819`)
passed all 181,576 pairs in AVX-512. The six regression vectors are
also checked in scalar mode and against the directed enclosures.

The [corrected logf ledger](../tests/oracle/evidence/full/logf.gz)
at `c0cf3c0f` covers all 2³² input words under the same scalar protocol
with zero differences, unresolved cases or signaling outputs.

The post-repair Apple check used the same 181,576 directed pairs as
the AVX-512 check. All passed on M5 Pro scalar, NEON and Metal.
[SiLU](../tests/oracle/evidence/full/siluf.gz) also passed its separate
full-domain scalar test on z at `c0cf3c0f`.

## Sigmoid saturation is a different question for the composite graph

**Refuted** for the named direct threshold in the inherited Lean and
kernel comments. At `75a79f76`, `sigmoidSatBits` was `418a7127`.
The only numerical theorem about that word compared it to infinity.
The plateau theorem assumed saturation. In the compiler header a
comment also used `41851593` for the separately rounded expression.
The pass actually searches for a cut. The implementation of the direct
kernel short-circuits at 17.5, so neither comment establishes a wrong
runtime output.

At `c0cf3c0f`, `build/oracle-log sigmoidf 418a7127` (or
`build/oracle` after rebuilding there) returns `3f7fffff`, as does
the independent enclosure. Replay the remaining rows by substituting
the given inputs. For the last two, use `expf` on the sign-flipped
input and apply nearest-even binary32 addition and division.

| Computation | Input x | Rounded exp(−x) if used | Result |
|---|---|---|---|
| Direct | `418aa122` | — | `3f7fffff` |
| Direct | `418aa123` | — | `3f800000` |
| Composite | `41851591` | `33800010` | `3f7ffffe` |
| Composite | `41851592` | `337fffff` | `3f800000` |

The direct result reaches one when exp(x) ≥ 2²⁵−1. The separately
rounded expression reaches one when its rounded exp(−x) is at most
2⁻²⁴. The addition then rounds to one before division. These are
different contracts, even when exp itself is correctly rounded.

[ActivationPlateau](../AsIf/Optimizations/ActivationPlateau.lean)
proves both finite tails using 1 + exp(−a) for a ≥ 0. Its reciprocal
rounds to one on every finite binary32 input with magnitude at least
`418aa123` on the positive side. Its logarithm rounds to zero from
`c2cff1b5` through `ff7fffff` on the negative Softplus side. Each
immediately preceding magnitude is checked separately. At the first
negative value before underflow, `c2cff1b4`, the rounded result is
the least positive subnormal. The proofs include a uniform gap above
one for each fixed log argument, including those at the very largest
finite inputs. [SigmoidCompare](../AsIf/Optimizations/SigmoidCompare.lean)
also checks both composite rows with IEEE addition and division and
derives the direct-versus-binary64 disagreement at `34c00000`. The
actual LLVM preimage search and its compile-time exponential approximation
are outside these theorems.

## An arctangent counterexample

**Refuted** for the inherited scalar kernel. The
[full scan](../tests/oracle/evidence/atanf-c0cf3c0f.txt.gz) at
`c0cf3c0f` (binary
`f6af76d602b8eba69c433d494f45cf4273d8f04b194ecb21f6258cf85d2253ba`)
used the [same partition](exp2-rounding.md#evidence-and-replay).
Two sign-related mismatches, no unresolved points. Replay
`build/oracle atanf 3d8d6b23` or the opposite sign at `bd8d6b23`.
The magnitude of the true result is strictly between
0.0689425654709339160124840833 and 0.0689425654709339160124840834.
[At 53 significant bits](../tests/oracle/orders.c) the magnitude is
`0x1.1a6385p-4`, which narrows to `3d8d31c2`. The direct 24-bit
answer has magnitude `3d8d31c3`. In both cases restore the input sign.

Both failed on the original scalar header, z AVX-512 and M5 Pro scalar,
NEON and Metal. The z system `atanf` and
[CORE-MATH atanf](https://gitlab.inria.fr/core-math/core-math/-/blob/df4d068f2408344133a0963b08b80ef6b0752fd2/src/binary32/atan/atanf.c)
agreed with the direct result on both words. Narrowed system `atan`
missed both. Same compiler and flags as the sine comparison with
`atan` and `atanf` as the builtin exclusions.

The [sine](../tests/oracle/evidence/full/sinf.gz) and
[cosine](../tests/oracle/evidence/full/cosf.gz) ledgers are from
`6121154e` after the three new magnitude entries. The corrected
scalar kernels passed the entire domain independently. These ledgers
are separate from the targeted mixed-lane accelerator checks.

## Checking the natural function dictionaries

[The generated obligations](../AsIf/Optimizations/NaturalTables.lean)
cover the stored pairs for log, log1p, exp, expm1, sigmoid, SiLU,
Softplus, Mish, tanh, sinh, cosh, coshm1, sech, logcosh, sigmoid and
tanh derivatives, tanh(x)/x, sinh(x)/x, exprel, exp(−x²), softsign,
Laplace CDF, logit, log1mexp and inverse Softplus. They also cover
sign reuse for tanh, sinh and cosh, the negated Softplus pairs for
LogSigmoid, and the negative expm1 entry used by ELU. The signs and
formulas are in [ActivationBoundary](../AsIf/Optimizations/ActivationBoundary.lean).
For logarithm and log1p use [LogBoundary](../AsIf/Optimizations/LogBoundary.lean).

The generator supplies proposed outputs. For each listed pair the
kernel checks separation from the adjacent rounding midpoints and
the proof extends that result to the complete set of midpoints.
The specification uses finite binary32 inputs and nearest rounding,
and the proof covers no other input by interpolation. Special values,
tie handling, the runtime lookup, and whether a correction is needed
are separate checks. To replay the link to source and the proofs use
`make oracle-filters proof`. Regenerate only after inspecting changes
to the tables, using `python3 -B tests/oracle/certificates.py --write`.

After adding one positive arctangent key, regenerating both masks and
restoring the input sign after lookup, all 181,582 directed pairs
(input SHA-256 `5a74ce72b05d5e8d211ee2faa4ea94bbb2d2b6701bcb5dfd811f793cbb463325`)
passed AVX-512 and M5 Pro scalar, NEON and Metal. The paired
arctangent vectors are also in the scalar regression. The
[asin](../tests/oracle/evidence/full/asinf.gz) and
[acos](../tests/oracle/evidence/full/acosf.gz) archives are separate
full-domain checks at `6121154e`.

## A tail midpoint in inverse erfc

**Refuted** for the inherited scalar all-input claim. At `34247c90` the
`75a79f76` and `958441d8` scalar tails both return the expansion
`406d873e + 34000000` (words interpreted as floats). Its exact sum
`m = 0x1.db0e7dp+1` is halfway between `406d873e` and `406d873f`. The
final addition correctly chooses the even lower word. The expansion has
already lost the information needed to choose the upper word.

At `958441d8` this was the only failure in the [512-shard
scan](../tests/oracle/evidence/erfcinvf-958441d8.txt.gz) of all binary32
encodings in the scalar build. The uncompressed log has SHA-256
`9bcd46642b5a07c61838e70f4ce60d84894e07b35071fac6cb481bd437e7513b`,
binary `9e375dc6fb0b69dc38d478c552b9efa9f964de70b843ad3f96ba1f3f77529b12`.
Reproduce the failure with `build/oracle erfcinvf 34247c90` at that
revision. The pre-repair AVX-512 test on z, Apple M5 Pro scalar,
NEON and Metal trials each gave `406d873e` on the same word. These
additional checks involve one counterexample, not full device sweeps.

An independent [forward check](../tests/oracle/inverse.c) using MPFR
at 160 bits establishes the strict inequalities
`erfc(m) > x > erfc(m + 2^-52)` with outward rounding. Since erfc
strictly decreases, the inverse lies between m and the next binary64
midpoint. Thus **even a correctly rounded binary64 inverse** would
choose m, and converting it to binary32 gives the wrong word.
Arb independently encloses the inverse between
`3.71137964725494385920985738` and `3.71137964725494385920985739`.

The same test runs forward midpoint checks on every dictionary entry
for inverse erf, inverse erfc and inverse normal CDF. At each candidate
it also requires rejection of both adjacent answers. Its directed
bounds must separate strictly. Insufficient precision fails the test.
It neither needs an inverse implementation nor uses the candidate to
determine which side of an input a boundary falls on.

At `d97a7b08` the scalar and Metal dictionaries store 32 entries
(256 bytes of pairs, plus 16 bytes of filter constants in each source).
The scalar and AVX-512 regression checks passed on z. A subsequent
corpus also includes both signs and adjacent words at all 41 scaled
I₀ and 39 scaled I₁ exceptional magnitudes. All 182,140 pairs (input
SHA-256 `f2f0998eb672fa03501a5bbacff0edaf2b9c8910f84c385523cfd5a26539440e`)
passed AVX-512 on z and scalar, NEON and Metal on the M5 Pro,
with the same generated reference file.
The [coverage index](../tests/oracle/evidence/full/index.tsv) lists
separately which revisions have a complete scalar replay.

The corrected scalar build at `565d4ded` completed a [separate
512-shard run](../tests/oracle/evidence/full/erfcinvf.gz) on z. It
matched the oracle's value contract on all 2³² inputs. The binary
SHA-256 starts with `81bd31a58703`. Both the raw shards and the
retained ledger reproduced the summary in the index. This is an
exhaustive comparison for that binary. Only the smaller corpus above
ran on the other backends.

## Which failures the regression job actually exercises

At `f2497ddf` replacing each of the 51
[initial mismatches](../tests/oracle/evidence/75a79f76.txt) with its
function's valid half-input record kept the same 181 rows and function
sequence. Both x86 drivers printed zero mismatches and the CI reader
accepted the summaries. Recomputing references **for the substituted
inputs** cannot detect this loss. The file also omitted seven witnesses
from [the tail experiment](../tests/oracle/evidence/tails-7804b6f1.txt).
They cover `j1f`, `trigammaf`, `e1ef`, `logndtrf` and `logerfcf`.
The interval oracle confirmed the missing answers independently.

The [regression driver](../tests/oracle/regression.py) now compares the
188 source rows to a fixed digest and reads the archived input/answer
pairs. It requires all 74 distinct retained failures from those sources,
including overlap. It also checks a panel file with a separate digest.
For each original case this contains a uniform row and every rotation
of that case among 15 half inputs, with and without a signaling and a
quiet NaN in neighboring lanes. The driver requires zero mismatches
and no signaling output for this corpus. Repeated rows and half inputs
make the panel count a measure of lane exercise only.

The scalar and AVX-512 drivers on z and the scalar, NEON and Metal drivers
on an Apple M5 Pro matched all 188 base cases and 99,264 panel elements.
[Reproduction](running.md#fixed-math-regressions) uses the same inputs
across machines. This tests actual entry points, including any fallback
they choose. Agreement does not show which internal path was taken.
The general streaming harness retains its NaN-class contract.

As a separate corruption check on z, flip the low bit of lane 15
after every `exp2f` return in [simd.c](../tests/oracle/simd.c).
The original 188-row invocation still reports zero errors. The expanded
one fails, for example `3b429d37` returned `3f804384` instead of
`3f804385`. The digest protects this particular placement. SIMD entry
points may dispatch some lanes to the scalar algorithm.

## Four errors missed by two test suites

What does a clean sample tell us about the polynomial inside `atanhf`?
Change the AVX-512 coefficient `3d690c3d` to `3d6d0c3d` once in a private
copy of [the header](../kernels/x86_64/math_core_avx512.h). The [capture](../tests/oracle/evidence/vector-fault.json)
uses the same scalar object and the same driver sources for clean and edited
builds. The full sweep fed groups of 16 consecutive words to the entry
point on a Ryzen 9 9950X. These are faults planted in this project.

| [Input set](../tests/oracle/vector_fault.py) | Clean mismatches | Edited mismatches |
| --- | ---: | ---: |
| 188 historical cases and 99,264 panel elements across functions | 0 | 0 |
| 182,140 generated cases across functions, including 1,686 for `atanhf` | 0 | 0 |
| All $2^{32}$ words for `atanhf` | 0 | 4 |
| The historical cases with four extra packets of 16 words each | 0 | 4 |

Here are all the mismatches from the [AVX-512 run](../tests/oracle/evidence/vector-fault.json).
The [NEON control](../tests/oracle/evidence/ports-full.json) produced the
same triples. Both vector kernels implement closely related formulas.
Agreement between them cannot decide which answer is right.

| Input | Edited result | Reference |
| --- | --- | --- |
| `3e68ae50` | `3e6cd07a` | `3e6cd079` |
| `3e6f8d79` | `3e74126e` | `3e74126d` |
| `be68ae50` | `be6cd07a` | `be6cd079` |
| `be6f8d79` | `be74126e` | `be74126d` |

The [sweep](../tests/oracle/vector_sweep.c) checks each finite word
against [the scalar object](../tests/oracle/candidate.c). Quiet NaNs may
differ in sign and payload. It counts every error but prints just the first
one per worker. The four failing 65,536-word chunks have different indices
modulo six. Using six workers therefore lets us compare the complete set
of diagnostics. The clean comparison and [FLINT reference](../tests/oracle/check.cpp)
agree at the four inputs.

We can check the expected words independently. For $x$ the magnitude
of an input in these packets, sum $x^k/k$ for odd $k$ through 23. The
omitted positive tail is at most $x^{25}/(25(1-x^2))$. Both rational
endpoints round to the same binary32 word on all 64 inputs. Restore the
sign by odd symmetry. This [calculation](../tests/oracle/vector_fault.py)
uses the spacing in the single binade containing these answers. Its
range checks rule out applying that shortcut across a binade boundary.

The packet test retains each witness in the same lane with the same
neighboring words. It also changes one expected answer and requires
that exact mismatch. The [reader tests](../tests/oracle/test_vector_fault.py)
try missing, duplicated and misreported errors. The [two source
mutations](../tests/mutations.py) ask different questions. `vector-coefficient`
requires the archive checker to flag stale evidence. `atanh-packets` must
observe the four wrong results in a new binary. See the [run guide](running.md#independent-math-reference).
