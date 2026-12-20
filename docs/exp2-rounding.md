# Two missed rounding boundaries in binary32 exp2

**Refuted** for CLM-025's inherited claim of zero errors in `exp2f`.
Both results were independently found by a directed enclosure scan on z.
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
significand. The inherited [test](../tests/kernels/math_core_cr.c)
used `(float)exp2((double)x)`. Even a correctly rounded binary64 library
will select the wrong neighbor via this route. The candidate itself uses
two binary32 words. Before scaling, `asif_exp2_df_core` returned
`(0x1.008708p+0, 0x1p-24)` with exponent 0 and
`(0x1.f58d6p+0, 0x1p-24)` with exponent −1. These too give the
midpoints. Neither input was in the correction table. Hardware FMA and
gradual underflow do not prevent this loss. On z, direct system
`exp2f` got both right.

## Evidence and replay

The original header SHA-256 is
`2722a27af521a4303543d713500f36e14fd9b30cc96f1b07095e1ec3c7b2a8c1`.
To reproduce the failures in this checkout, use the unchanged baseline
header with [the minimal row](../tests/oracle/exp2_row.c).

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
The archive prefixes each range's output with its zero-based index
and a tab. Range i contains the 2²³ consecutive raw words starting at
i·2²³. All 512 were checked, with two discrepancies, zero unresolved
inputs and zero signaling outputs. The equivalent sequential command
at that revision is `build/oracle exp2f 0 100000000`. It reports failure,
as it should. The same two words failed in targeted runs on Ryzen 9950X
scalar and AVX-512 and physical Apple M5 Pro scalar, NEON and Metal.
Only the x86 scalar result above covers the full domain.

## Consequence for model execution

The positive input cannot occur after subtracting an actual row maximum.
The negative input can. In [the training fixture](../tests/kernels/scilin_det_train.c),
take two tokens and 64 channels. Set Q[1,0], V[0,0] and dO[1,0] to one,
K[0,0] to `be28e497` and everything else to zero. The two scores in row
one are `bcf3a937` and zero after the binary32 scale `3e38aa3b`. Both
weights lead to denominator `3ffd6358` and reciprocal `3f0151c6`.
The fixture multiplies by that rounded reciprocal. P[1,0], O[1,0] and
dV[0,0] therefore change from `3efd5c73` to `3efd5c74`. The other
factors in the two dot products are just zeros and ones. This demonstrates
an observable change under a fixed operation order, without asserting that
the overall attention formula is correctly rounded.

## Correction

The scalar and Metal tables now contain the two missing words and their
64-bit membership filters have been recomputed. AVX-512 and NEON use the
same filter and scalar fallback. The JAX table includes the pair. The
standalone CUDA suite is regenerated with the matching six-function
prefix of the header. Its host-only check exercises RoPE. Neither a JAX
source edit nor the host check establishes physical CUDA or TPU behavior.

The legacy scalar and CUDA count comparisons now substitute the two direct
MPFR results when a binary64 proxy would fail. They remain proxy checks.
The independent tests use the directed enclosures, plus the MPFR graph
check. The updated scalar and AVX-512 regression corpus, including both
cases, runs under `make oracle-regression`. The extra inputs also change
the legacy stratified hash, which includes the correction table itself.

The corrected regression run on z and on the Apple M5 Pro produced the
expected row word `3efd5c74`. On the larger corpus (input SHA-256
`51699b273d22e0cd62d964c7c8be8a176cd0afa5ab4c94c6dd66d93dd6e5cdfb`),
AVX-512, Apple scalar, NEON and Metal each agreed on 181,528 cases.
The M5 run used [the same script](../tests/oracle/check-apple.sh) and
the vectors from z. This is differential evidence.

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
`build/oracle log2p1f 4ebd09e3` independently reproduced those words.
The statement assumes a correctly rounded binary64 operation when
interpreting the two-stage result. An arbitrary platform libm may differ.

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

A [separate full rerun](../tests/oracle/evidence/full/exp2f.gz) at
`4b93645a` on z verified the corrected scalar implementation under
the same flags. All 2³² inputs agreed with the independent reference,
including 562,998,112 cases requiring refinement. This is exhaustive
empirical evidence for this program. The proof covers the hard inputs
described above.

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
