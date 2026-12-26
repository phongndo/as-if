# Two missed rounding boundaries in binary32 exp2

The [inherited zero-error claim](math-audit.md#clm-025-correct-rounding-on-the-inherited-scalar-implementation)
fails on two inputs. At both, the implementation and its binary64 reference
agreed on the **wrong** binary32 word under round-to-nearest, ties to even.
A [directed enclosure scan](../tests/oracle/evidence/exp2f-961119af.txt.gz)
on z exposed the errors. The corrected implementation is covered separately
by CLM-025a and CLM-025h in the [register](claim-register.md).
Both inputs were already known in [CORE-MATH](https://core-math.gitlabpages.inria.fr/).
The locally available [exp2f source, revision df4d068f](https://gitlab.inria.fr/core-math/core-math/-/blob/df4d068f2408344133a0963b08b80ef6b0752fd2/src/binary32/exp2/exp2f.c#L122)
handles them explicitly. This is a counterexample to this project's validation
method. No priority is claimed for the inputs.

| input | exact value enclosed between | rounded binary64 | inherited word | correctly rounded binary32 |
|---|---|---|---|---|
| `3b429d37` | 1.00206047296524057536697430 and 1.00206047296524057536697431 | `0x1.008709p+0` | `3f804384` | `3f804385` |
| `bcf3a937` | 0.979594260454177863788105117 and 0.979594260454177863788105118 | `0x1.f58d61p-1` | `3f7ac6b0` | `3f7ac6b1` |

For both inputs the exact result is just above a binary32 midpoint.
Each binary64 result **is** the midpoint. The lower neighbor has an even
significand. At `75a79f76` the [test](../tests/kernels/math_core_cr.c)
used `(float)exp2((double)x)`. Even a correctly rounded binary64 library
will select the wrong neighbor via this route. The candidate itself uses
two binary32 words. Before scaling, `asif_exp2_df_core` returned
`(0x1.008708p+0, 0x1p-24)` with exponent 0 and
`(0x1.f58d6p+0, 0x1p-24)` with exponent −1. These too give the
midpoints. Neither input was in the correction table. Hardware FMA and
gradual underflow do not prevent this loss. The study also reports
correct results from the system `exp2f` on z. The archived mismatch
log contains only the candidate and reference words.

## Evidence and replay

The original header SHA-256 is
`2722a27af521a4303543d713500f36e14fd9b30cc96f1b07095e1ec3c7b2a8c1`.
With that revision in local Git history, use the unchanged baseline
header with [the minimal row](../tests/oracle/exp2_row.c). Inspect the
printed words as well as the exit status. The failure should show both
inherited words from the table above and `P[1,0]` equal to `3efd5c73`.

```sh
mkdir -p build/exp2-old
git show 75a79f76:kernels/x86_64/math_core_cr.h >build/exp2-old/math_core_cr.h
clang -O2 -std=c11 -mfma -ffp-contract=off -fno-fast-math -Ibuild/exp2-old \
  tests/oracle/exp2_row.c -lm -o build/exp2-old/row
build/exp2-old/row  # exits 1
nix develop .#oracle --command make build/oracle-orders
./build/oracle-orders
```

[MPFR at 24 and 53 significant bits](../tests/oracle/orders.c) checks both
rounding paths independently of Arb. All results in this comparison are
normal. The [full scan](../tests/oracle/evidence/exp2f-961119af.txt.gz)
uses the unchanged exp2 implementation in `961119af`, Clang 23.1.5,
[the scalar flags](math-audit.md#full-scalar-sweeps-on-z) and binary
`6e1ff12bd9e927841c6368ae9d4dc3544325c9f2cebc687a71783a0a8fbb2129`.
The archive prefixes the first line of each range with its zero-based
index and a tab. Range i contains the 2²³ consecutive raw words starting at
i·2²³. All 512 were checked, with two discrepancies, zero unresolved
inputs and zero signaling outputs. The equivalent sequential command
at that revision is `build/oracle exp2f 0 100000000`. It reports failure,
as it should. The contemporary notes also report the same two errors
in targeted Ryzen 9950X scalar and AVX-512 and Apple M5 Pro scalar,
NEON and Metal runs. The archived failing scan covers x86 scalar only.

## Consequence for model execution

The positive input cannot occur after subtracting an actual row maximum.
The negative input can. Construct a two-token example with 64 channels
using the operation order in [the training fixture](../tests/kernels/scilin_det_train.c).
Set Q[1,0], V[0,0] and dO[1,0] to one,
K[0,0] to `be28e497` and everything else to zero. The two scores in row
one are `bcf3a937` and zero after the binary32 scale `3e38aa3b`. Both
weights lead to denominator `3ffd6358` and reciprocal `3f0151c6`.
The fixture multiplies by that rounded reciprocal. P[1,0], O[1,0] and
dV[0,0] therefore change from `3efd5c73` to `3efd5c74`. The other
factors in the two dot products are just zeros and ones. The
[row test](../tests/oracle/exp2_row.c) evaluates the score, exponentials,
sum and one probability. It prints that probability under all three
names. The two dot products follow by substitution. The training fixture
itself uses 64 pseudorandom tokens. This example gives no frequency
estimate or evidence about training quality.

## Correction

The [scalar](../kernels/x86_64/math_core_cr.h) and
[Metal](../kernels/metal/asif_math_core_cr.metal) tables contain the
two missing words. [AVX-512](../kernels/x86_64/math_core_avx512.h) and
[NEON](../kernels/aarch64/math_core_neon.h) use a membership filter and
scalar fallback. The [JAX](../kernels/tpu/asif_scilin_tpu.py) and
[standalone CUDA](../kernels/cuda/asif_math_sci_cuda.cu) tables also
include the pair. For separate execution evidence see
[what the vector and device sweeps observe](math-audit.md#what-the-vector-and-device-sweeps-observe).
The CUDA sweep there concerns the scalar header compiled for CUDA.

The older scalar and CUDA count comparisons now substitute the direct
MPFR results for these two inputs. Other inputs still use a proxy.
The independent tests use the directed enclosures, plus the MPFR graph
check. The [regression vectors](../tests/oracle/regression.vectors) begin
with the two direct results. [`make oracle-regression`](../tests/oracle/targets.mk)
runs the row and scalar cases and adds AVX-512 on x86-64.
The older stratified hash changes because it includes the correction
table itself.

The historical corrected regression on z and on the Apple M5 Pro reported the
expected row word `3efd5c74`. On the larger corpus (input SHA-256
`51699b273d22e0cd62d964c7c8be8a176cd0afa5ab4c94c6dd66d93dd6e5cdfb`),
AVX-512, Apple scalar, NEON and Metal each agreed on 181,528 cases.
The M5 run used [the same script](../tests/oracle/check-apple.sh) and
the vectors from z. The count and digest describe that sample. The script
alone cannot recover the old stream or its device logs.

The [corrected scalar ledger](../tests/oracle/evidence/full/exp2f.gz)
at [`4b93645a`](../tests/oracle/evidence/full/index.tsv) records a separate
exhaustive run on z under the same scalar flags. All 2³² inputs agreed
with the oracle, including 562,998,112 cases requiring refinement.
The [reader of the result words](../tests/oracle/check.cpp) compares
non-NaNs bitwise and counts signaling outputs separately. NaN payloads
are outside the comparison.

## Independent proof of the two rounding errors

[`double_rounding`](../AsIf/Optimizations/Exp2Boundary.lean) determines
both rounded binary32 and binary64 results at each input and narrows the
latter with `IEEE754.f64ToF32Mode .rn`. No floating-point library or
polynomial constant occurs in the proof. The exact mathematical question
is algebraic. For a finite binary32 input write x = ±m/2¹⁴⁹ using the
integer grid. The output raised to 2¹⁴⁹ is 2ᵐ or its reciprocal. The
positive power is strictly increasing, so raising each midpoint to
the same integer power and clearing denominators gives the exact cuts.
`rounded_spec` proves the bit-selection rule across the output grid,
including ties to even at the boundaries.

Direct evaluation of these integers would be impractical. The
[certificate checker](../AsIf/Optimizations/DyadicPower.lean) starts
with a rational midpoint or its reciprocal, separates its exponent and
squares 149 times. At every step it divides integer significands with
outward rounding. Induction bounds the true power by those estimates.
A strict comparison of the final exponent and digits suffices here.
The scale 2²⁵⁶ is a choice for these witnesses. If a test fails to
separate the values, the checker proves nothing. All computations are
kernel-checked. The result establishes exact rounding at these inputs,
without verifying the implemented polynomial or the full compiler path.

## The inverse comparison for log2

For a rational argument a/b ≥ 1, compare (a/b) raised to 2^(q+1)
with 2 raised to the integer representing the adjacent output midpoint.
Here q is the exponent of the denominator for the output grid. Invert
ratios below one and restore the sign. The same proof works for log2p1
when 1+x is formed exactly on the input grid.

The inherited `log2p1_f64_double_rounding_trap` merely compared three
supplied integers. [Its replacement](../AsIf/Optimizations/Exp2m1Log2p1Compare.lean)
uses the [rational cuts](../AsIf/Optimizations/Log2Boundary.lean).
For input `4ebd09e3` it derives `41f48013` directly, or
`403e900270000000` at binary64 and then `41f48014` when narrowed.
For a separate comparison, `build/oracle log2p1f 4ebd09e3` prints
the direct and narrowed words when both enclosure endpoints agree.
The two-stage result assumes a correctly rounded binary64 operation.
An arbitrary platform libm may differ.
In the same module `log2p1_shifted_pole_exact` assumes the domain and
endpoint laws in `ShiftedPoleMonotone`. It supplies no independent
check of those hypotheses for a kernel.

## Thresholds for exp2m1

The original endpoint results constructed unrelated piecewise functions
on an ordered domain. They established the possibility of a plateau,
without determining a threshold for the actual function.
[The revised results](../AsIf/Optimizations/Exp2m1Log2p1Compare.lean)
cover **every finite binary32 input word** on their respective sign
branches. Negative inputs round to −1 precisely at and below −25.
Nonnegative inputs overflow precisely at and above 128.

For the [magnitude comparison](../AsIf/Optimizations/Exp2m1Boundary.lean)
at a midpoint M/D, the corresponding test against 2^|x| uses (D+M)/D
for positive x and D/(D−M) for negative x. Midpoints at or above 1
are unreachable on the negative branch. Monotonicity follows on each
branch from the exact power inequalities. The lower plateau starts
at a tie, resolved by the even significand of 1. A strict certificate
excludes the adjacent magnitude below 25. Two strict certificates
separate the adjacent inputs on either side of the overflow cut.
These are proofs about the rounded mathematical values. They do not
verify the approximation, memory operations or compiler rewrite.

## Certifying the stored base-two corrections

[BaseTwoTables](../AsIf/Optimizations/BaseTwoTables.lean) checks every
listed input and expected output for exp2, exp2m1, log2 and log2p1 against
these exact definitions. The [generator](../tests/oracle/certificates.py)
emits obligations from the scalar table. It supplies no proof of the
output words. Each theorem applies its certificate soundness lemma to
every pair in the list. Replacing `3f804385` with `3f804384` in a copy
of the generated module caused kernel rejection. These results say
nothing about how execution reaches a table entry. The source comparison,
disabled-table experiment and runtime tests check different obligations.

## Which proof covers the scalar program?

The [generated scalar definition](math-core-lean.md#from-c-to-lean) has a
separate proof. [`exp2f_correct`](../real/AsIfReal/Exp2.lean) gives the
nearest-even result for real 2^x at every finite binary32 input.
[`exp2m1f_correct`](../real/AsIfReal/Exp2m1.lean) covers finite inputs
and [`log2p1f_correct`](../real/AsIfReal/Log2p1.lean) assumes a finite
input above −1. [`Spec32`](../real/AsIfReal/Machine/Spec32.lean) handles
the remaining input classes. These results trust the translation from C.
They do not certify the historical executable or the attention graph.
