# Correct BF16 FMA with one nearest-even binary32 FMA

[How much of the addend must survive?](bfone-message.md) · [Measurements](bfone-results.md)

Given three BF16 input words, compute `a*b+c` with **one final rounding**
to BF16. The following implementation needs no directed rounding and no
native BF16 arithmetic. It works even if the product would underflow or
overflow binary32. Compute the product and sum in a *fused* operation.
This version quiets **any** wide NaN. The [x86-64 LLVM
pass](#llvm-lowering) takes advantage of the narrower set of NaNs allowed
by the IR.

```text
wide(x) = reinterpret_as_float32(uint32(x) << 16)
r = raw_uint32(fma_nearest_even(wide(a), wide(b), wide(c)))
m = r & 0x7fffffff
d = uint32(c & 0x7fff) << 16
far = d != 0 && d + 0x08000000 <= m
inc = far ? ((r >> 31) == (c >> 15)) : ((r >> 16) & 1)
return uint16(m > 0x7f800000 ? ((r >> 16) | 64)
                            : ((r + 32767 + inc) >> 16))
```

Use unsigned 32-bit operations including the comparison. The sum testing
`far` fits in 32 bits even at the largest addend. There is no test for a
tie: changing `inc` affects the high word only when the low word is
`0x8000`. Outside that case ordinary rounding and the corrected version
agree. The [round-to-odd algorithm](odd.md) needs two directed FMAs and
applies to binary16 as well.

The 261-bit precision bound below and the approach of repairing one binary32
FMA at a midpoint were [published earlier](#prior-work). This page gives an
integer repair using the **wide result and the addend word**, a Lean proof
on all words, a sharpness proof for the precision bound and exact error
counts. The repair tests for zero and compares magnitudes before using
the signs.

[BFOne.lane_correct](../AsIf/Optimizations/BFOne/Bits.lean) proves this
sequence for **every triple of 16-bit words**. It uses nearest-even and
gradual underflow, with the same exponent range as binary32 and seven
stored fraction bits. It observes both zero signs, infinities and every
finite bit. Given any NaN encoding produced by the wide FMA, it quiets
the NaN and retains the sign and high payload, including when the low
payload would disappear. The arithmetic specification allows arbitrary
NaN encodings. Status flags, traps, alternate rounding modes and errno
are outside the contract. Correct rounding of the hardware FMA is an
assumption.

## Why the addend suffices

The addend's sign and exponent alone lose information. Take factors
`3fc0` and `3f83`. Their exact product is the midpoint `3fc48000` in
binary32. Adding `0000` leaves the [exact tie](../AsIf/Optimizations/BFOne/Examples.lean)
and BF16 rounds to `3fc4`. Adding `0001` instead increases the exact sum
by 2⁻¹³³, less than half a binary32 step. The same wide word now requires
`3fc5`. Both addends have sign and exponent fields of zero.

Work in units of `2⁻²⁶⁶`, the square of the least BF16 subnormal.
Orient the product `P` and scaled addend `C` by the exact sum's sign,
so `P+C ≥ 0`. A narrow midpoint `M` has a binary32 code ending in
`0x8000`. In its neighborhood the binary32 step is `U` and the BF16
step is `65536 U`, even at the subnormal boundary. The highest midpoint
uses the virtual power of two above the largest finite value. Both ties
`M ± U/2` round to `M` in binary32.

Suppose `|P+C−M| ≤ U/2`. [BFOne.isolate](../AsIf/Optimizations/BFOne/Midpoint.lean)
proves a dichotomy:

* If `far` holds, `0 < |C| ≤ 255 U`. The midpoint is in the normal range.
  The product has an integer significand at most `255² = 65025`, so at
  this magnitude `P` is divisible by `256 U`. So is `M`. Their distance
  is at most `255.5 U`. Hence **`P = M`**. The addend sign relative to
  the sum determines which side of the tie is correct.
* Otherwise `C` is divisible by `U`. A BF16 addend is at least `32768 U`
  away from `M`, so `|P| ≥ 32767.5 U`. The same significand bound implies
  that `P` is divisible by `U`. Hence **`P+C = M`**. Keep ties to even.

`wide_cut` and `reduce_cut` compare the two computations at every BF16
boundary. [Float.lean](../AsIf/Optimizations/BFOne/Float.lean) restores
the sign, handles exact cancellation and exceptional inputs, and connects
both arithmetic grids to the [signed FMA specification](../AsIf/Float/Fused.lean).
[Bits.lean](../AsIf/Optimizations/BFOne/Bits.lean) proves the actual
shifts, masks, unsigned comparison, addition and truncation.

## How often does double rounding change the answer?

[Census.errors and Census.triples](../AsIf/Optimizations/BFOne/Census.lean)
prove **732,836,715,056 errors among 278,189,309,952,000 ordered finite
input triples** (about 0.26343% under uniform sampling of those words).
Both signed zeros count separately. This compares a correctly rounded
binary32 FMA followed by gradual BF16 narrowing with a correctly rounded
BF16 FMA. Extra flushing in a particular conversion instruction and
application input frequencies are separate questions.

The [signed error characterization](../AsIf/Optimizations/BFOne/Error.lean)
requires a product magnitude exactly on a midpoint, a nonzero addend of
magnitude at most `U/2`, and the unique addend sign that moves the exact
sum away from the even endpoint. A smaller sign-adjusted addend, including
one right at the binary32 tie, can thus defeat a seemingly generous amount
of intermediate precision.

The proof counts these triples without evaluating a function on every
one. [Index.lean](../AsIf/Optimizations/BFOne/Index.lean) factors each
nonzero BF16 magnitude on the `2⁻¹³³` grid uniquely as `u · 2^e`, with
`u` odd in `1..255` and `0 ≤ e ≤ A = 260 − floor(log₂ u)`. Write `v, B`
for the other factor and `w` for the sum of their exponents. For an error:

* `257 ≤ uv ≤ 511` and `149 ≤ w ≤ 385`.
* There are `min(w,A) − max(0,w−B) + 1` exponent splits, four pairs
  of multiplicand signs, and exactly one addend sign for each.
* The count of nonzero addend magnitudes is `2^(w−149)` for `w < 156`
  and `128(w−155)` otherwise.

[Count.lean](../AsIf/Optimizations/BFOne/Count.lean) sums over `w`.
There are 281 ordered odd-factor pairs. Up to `w = 253` each has
`w+1` splits. For `w = 254..260` the kernel evaluates seven small
sums. After 260, each successive `w` loses one split per pair.
`Census.lean` proves the map from these parameters to error triples is
injective and onto. [HasSize](../AsIf/Semantics/Size.lean) means there
exists a duplicate-free list of the stated length with exactly the
specified members. It also proves uniqueness of that length.

## How much precision suffices?

Among binary interchange formats with bias at least 127 and precision
at least 10, **261 significant bits** is the first intermediate precision
that always works for nearest-even promotion of a BF16 FMA. This is a bound
for exact widening of three finite BF16 inputs, a *fused* multiplication
and addition rounded once in the intermediate format, and a second
nearest-even rounding to BF16. It includes gradual underflow, signed
zero, and overflow to infinity. It concerns neither the number of
bits needed for the **exact** sum nor the cost of a corrected algorithm.

One input already distinguishes **every** precision `10 ≤ p ≤ 260`:
`7f40 3f81 8001`. The product is the midpoint above `7f41`. Subtracting
`2⁻¹³³` puts the exact sum just below the midpoint. At `p = 260` the
perturbation is exactly half an intermediate step, so even that wide
rounding returns the midpoint. Narrowing gives `7f42`; direct BF16
rounding gives `7f41`. **Both answers are normal.** Removing cases of
false overflow cannot lower the threshold.

[Precision.exact_iff, sharp and interchange](../AsIf/Optimizations/BFOne/Threshold.lean)
give the bound. `p` includes the hidden bit. The intermediate format
must have at least two extra significant bits and cover the normal
exponent range of BF16. The proofs give a concrete family with the same
eight exponent bits at every such width and a construction for the
[binary interchange formats](../AsIf/Float/Binary.lean) with bias at
least 127. Neither a restriction to IEEE standard storage widths nor
an assumption that the intermediate contains every exact product is
needed. The general statement uses `Odd.Extension` and `Precision.Width`
with `t = p−8`. It makes no assertion about `p = 9`.

Here is where the threshold comes from:

1. An intermediate rounding can change a BF16 rounding decision only
   by landing on the corresponding BF16 midpoint. At a normal midpoint
   the interval that rounds to it is closed and has width `2⁻ᵗ` BF16
   steps. At a subnormal midpoint this is an upper bound. See
   [Precision.window and cut](../AsIf/Optimizations/BFOne/Precision.lean).
   `adjacent` shows that a change crosses exactly one boundary and
   the twice-rounded magnitude code is even. This counts infinity next
   to the largest finite code; it gives no real-valued error bound there.
2. At `p = 24+d`, `d ≥ 0`, the entire interval fits in the one used
   by `isolate`. [BFOne.mismatchAt](../AsIf/Optimizations/BFOne/Error.lean)
   therefore gives the same product and sign conditions, with the
   smaller bound `|C| ≤ U / 2^(d+1)`. The set of errors can only shrink.
3. In the census above replace `149 ≤ w` by `149+d ≤ w` and use
   `choices(w−d)` for the addend count. The upper limit stays 385.
   The range is empty exactly when `d ≥ 237`, or `p ≥ 261`.
   `Census.strict` proves each intervening bit removes some errors;
   `Precision.antitone` proves no new finite triple becomes an error.

The product condition itself first holds uniformly at 24 bits.
For `4331 3fd1 bbff`, the product is `177 · 209/128 = 289 + 1/128`,
strictly between consecutive BF16 midpoints. Adding `−255/32768`
leaves `289 + 1/32768`. At 10 through 23 significant bits this rounds to
289, then to 288 (`4390`), instead of 290 (`4391`). It is an exact
intermediate tie at 23 bits and is representable at 24. See
`cancellation`, `low` and `cancellation_single`.

`Census.errorsAt` proves the count for every `p ≥ 24`. The following
values are kernel reductions (`Precision.counts`), with dedicated
`HasSize` statements for binary32, binary64 and binary128. The denominator
is the same 65,280³ triples in every row.

| Significant bits `p` | Mismatching ordered triples |
|---:|---:|
| 24 (binary32) | 732,836,715,056 |
| 32 | 680,848,031,504 |
| 53 (binary64) | 551,752,256,220 |
| 64 | 488,730,727,056 |
| 113 (binary128) | 252,129,758,060 |
| 128 | 195,834,632,096 |
| 237 | 2,965,283,420 |
| 256 | 4,504,136 |
| 259 | 434,180 |
| 260 | 144,352 |
| 261 and above | 0 |

The figure of 261 bits is [prior work](#prior-work), stated there as a
requirement with one counterexample. The theorem here proves that 261 bits
suffice and that every smaller precision from 10 bits up fails.

Zhao's [ARCH HDL, §4.3](https://arxiv.org/html/2607.23715v1#S4.SS3)
explicitly describes the double rounding of a BF16 operation through a
binary32 accumulator. Saiki et al., [*When Double Rounding is Correct*,
§§5.2, 7.1](https://arxiv.org/html/2610.09005v2#S5.SS2), give general
format-containment rules, including round-to-odd, and nearest-even
counterexamples on unrestricted real inputs. A finite threshold here
is possible because the inputs are **only sums attainable by BF16 FMA**.
This computation does not imply an analogous threshold on all reals.

## Cases that distinguish the algorithms

All values below are raw hex words. [Examples.lean](../AsIf/Optimizations/BFOne/Examples.lean)
checks the cases by kernel reduction.

| `a b c` | Binary32 FMA | Via binary32 | Corrected and exact | Case |
| --- | --- | --- | --- | --- |
| `7f60 3f92 8001` | `7f7f8000` | `7f80` | `7f7f` | False overflow |
| `0940 3f81 8001` | `09418000` | `0942` | `0941` | First eligible binade |
| `0003 4b01 8001` | `09418000` | `0942` | `0941` | Subnormal factor |
| `3f81 3fff 3880` | `40008000` | `4000` | `4000` | A 15-bin guard would fail |
| `3fc0 3f83 0000` | `3fc48000` | `3fc4` | `3fc4` | The zero check matters |
| `6f20 c1ca d864` | `f17c8000` | `f17c` | `f17d` | Negative product |
| `42e8 62d0 010a` | `663c8000` | `663c` | `663d` | Also fails via binary128 |
| `be40 ed3a 9edc` | `6c0b8000` | `6c0c` | `6c0b` | Opposite error via binary128 |

[NVIDIA/cccl #13262](https://github.com/NVIDIA/cccl/issues/13262) and
[the December 2026 host fix](https://github.com/NVIDIA/cccl/pull/13263)
document this problem and an alternative using a binary64 product, a
TwoSum residual, round-to-odd and direct narrowing. The last two cases
above come from the [regression test](https://github.com/NVIDIA/cccl/blob/022b6e812be89e83e203f41b3dcd1c1da0d0ffa4/libcudacxx/test/libcudacxx/std/numerics/c.math/fma_nvfp16_rounding.pass.cpp).
Its expected bits agree with the exact FMA. `BFOne.cccl` shows that
**ordinary nearest-even arithmetic in binary128 followed by nearest-even
BF16 conversion** gives different bits in both cases. The test comment
and pull request mention binary128 without specifying how ties were
handled. A [separate check in the discussion](https://github.com/NVIDIA/cccl/pull/13263#issuecomment-7691249956)
reports a million triples per type against exact Python fractions. The
two cases establish a limitation of using one ordinary rounded binary128
value as an oracle. They establish neither the provenance of the original
answers nor a defect in the merged TwoSum method. No CUDA execution was
involved.

## Prior work

* [LLVM #131531](https://github.com/llvm/llvm-project/issues/131531), opened
  in March 2025, reports that promoting a BF16 FMA to binary32 rounds twice.
  It derives the intermediate precision as `126 + 127 + 8 = 261` bits.
* A [comment there of 28 October 2026](https://github.com/llvm/llvm-project/issues/131531#issuecomment-6464984194)
  gives a complete algorithm. It computes one nearest binary32 FMA and tests
  whether the low half is `0x8000`. If so, it finds the side of the midpoint
  with a binary64 TwoSum and moves the result by one step.
* [musl `fmaf`](https://git.musl-libc.org/cgit/musl/tree/src/math/fmaf.c)
  detects a halfway pattern and adjusts by the sign of the residual.
* [Graillat and Muller](https://doi.org/10.1007/s00211-025-01487-2)
  study how to emulate an FMA using nearest rounding. In
  [§4.2, Algorithm 9 and Theorem 4.2](https://www-pequan.lip6.fr/~graillat/papers/NM-2025.pdf)
  they use a Dekker–Veltkamp decomposition of the product into an exact
  pair and compensated summation, with precision at least five and
  unbounded exponents. Here the fused operation is already available in
  binary32. The question is how to narrow its result for BF16 inputs
  with finite exponent ranges and gradual underflow.

Both LLVM sources predate this repository. The rule above differs from the
comment's algorithm in the repair step. It uses no binary64 arithmetic and no
explicit midpoint test. A search did not find that rule, a proof for either
algorithm, or the error counts. Priority is unresolved.

## Replay and independent check

```sh
make check replay
make bfone-census bfone-census-ubsan
make bfone-recount
make bfone-precision
```

On `z` (Ryzen 9 9950X, microcode `0xb404035`, Clang 23.1.5), the
[native census](../tests/llvm/bfone_census.c) loops over 1,065,369,600
ordered pairs of nonnegative finite BF16 encodings. It uses binary32
products, finds normal midpoints by their raw bits, computes the adjacent
step in binary64 and binary-searches actual BF16 addends. Subnormal
products cannot hide even the smallest nonzero addend. The scan uses
sign symmetry and the error characterization; it independently checks
the count without the odd factorization. It found 52,600,624 qualifying
signed product pairs and the same number of errors as Lean, including
30,146,560 at the overflow midpoint and 4,840,998,856 with a subnormal
factor. The latter breakdown is from the scan.

For each qualifying magnitude pair, the scanner also probes eight
signed cases, including zero, the last hidden addend and the next word.
Of 105,201,248 probes (including repeats), 65,750,780 changed on
double rounding. All corrected results matched a separate [576-bit
integer oracle](../tests/llvm/odd_oracle.h). The optimized and UBSan
builds agreed. These probes are a targeted hardware check. The exhaustive
triple result comes from the proof.

Flags: `-std=c2x -O3 -march=native -fno-math-errno -fno-fast-math
-ffp-contract=off -fno-lto -fPIC`, `-O2 -fsanitize=undefined
-fsanitize-trap=all` for the alternate build. The [build](../experiments/odd/targets.mk)
also checks the disassemblies for scalar hardware FMA.

```text
2d14368ea150588b06ac63ce6c1aebd459c6f707d7c2cffbde26de89b8cdf660  tests/llvm/bfone_census.c
9f23b78d1773fa94e63057d1c813afd623f3a68609715635ba4dc1571d2f3016  build/bfone-census
30a956f120cfc424f3a43b0c089d1c42565232efd9e62635054d522a56010c1a  build/bfone-census-ubsan
```

### A second count without the midpoint characterization

The [recount](../tests/llvm/bfone_recount.c) groups ordered pairs of
nonzero magnitude words by their **exact product**. For each occupied
group it reconstructs a representative pair and checks the product in
binary64. It tries every finite signed addend. For each it compares
ordinary double rounding and the integer repair with a third result
computed from the exact binary64 product, a TwoSum residual, rounding
to odd and integer narrowing to BF16. This uses neither the condition
for a hidden addend nor the formula for counting one.

One representative suffices because the fused value depends only on the
exact product and addend. A positive product accounts for all four factor
sign choices when the addends run over both signs. Reversing product and
addend signs reflects the answer except at exact cancellation, where both
answers are +0. If either factor is zero, the sum is representable already,
including the signed-zero cases. The count includes these triples
analytically. It does not execute an FMA for every input triple.

Coverage is a separate check from the error count. With `N = 65,280`
finite encodings the weighted nonzero pair count must be `(N−2)²`.
The checker counts actual finite addend visits, weights them by group
multiplicity and adds `(4N−4)N` triples for pairs with a zero factor.
The total must be `N³`. The earlier check inferred the zero-factor count
from the pairs it happened to visit and multiplied by a fixed addend
count. It could miss an omitted group or addend. Skipping the smallest
nonzero product group or skipping `+0` as an addend now fails coverage
even though neither omission changes the double-rounding error count.
These totals alone cannot detect an omission offset by a duplicate.

### Checking the precision curve

The [precision scan](../tests/llvm/bfone_precision.c) uses binary64
instead: every product and midpoint of interest is exactly representable.
For each first multiplicand it advances a pointer through the ordered
midpoints while increasing the second multiplicand. It finds 21,718
distinct occupied midpoints in the 1,065,369,600 ordered magnitude
pairs. A separate binary search in the BF16 values counts addends under
each half-step bound, using the signed error characterization. This
checks the sum without the odd-part representation or the table of
exponent splits. The [consumer](../tests/isa/BFOnePrecision.lean)
requires all 238 counts, in order, to equal `Census.count`.

For one product per occupied midpoint the program also probes zero, the
largest hidden addend with both signs when nonzero, and the next visible
addend with the sign that could cause an error. It rounds the sum on a
576-bit integer grid with an unbounded intermediate exponent, then
binary-searches the BF16 cuts and checks direct rounding against the
integer oracle. The additional probes include the two binary128 cases
above. At 53 and 113 bits it unpacks the actual binary64 FMA and glibc
`fmaf128` results and checks every intermediate bit against integer
rounding. The latter uses software binary128 on this x86-64 machine.
Both builds (same flags as the first scan, glibc 2.44) matched the
complete curve and agreed on **15,132,785 probes** with 2,397,759
discrepancies between direct and two-step rounding. This includes
78,798 binary64 and 68,600 binary128 FMA words. Probes are deliberately
concentrated near ties; their error frequency is not an estimate for
any input distribution.

```text
5f9d013a375c5560b8556df1ab6ef7fb4a7766f60e19654f06dad97c7ba85d50  tests/llvm/bfone_precision.c
22c43541d9cb873434bf819b030fbe23798987ae768fb45bbf412979f00cb0b2  tests/llvm/odd_oracle.h
6c3f4c0f770b0c37d9bca2247170ddb56a725d15de5450582e0e260ca6cd1ed6  build/bfone-precision
3287b69098e47d641594d04608d366050ac53d792bb39771191cb1ea6d38322b  build/bfone-precision-ubsan
50dbbf17792a262b5f3f44f9d57600f4952cbecd6690f14ab15e64fd3e34015b  build/bfone-precision.txt
```

## LLVM lowering

See [row and compiler timings](bfone-results.md) for comparisons with
the earlier exact pass, handwritten controls, and unmodified LLVM.

`opt -load-pass-plugin=build/AsIf.so -passes=as-if-bfone -verify-each`
opts into [BFOnePass](../llvm/BFOne.h). It targets ordinary
[`llvm.fma`](https://github.com/llvm/llvm-project/blob/llvmorg-23.1.5/llvm/docs/LangRef.md#L17168-L17198)
on x86-64, with explicit `+fma`, IEEE denormal modes for BF16 and binary32,
nearest-even rounding and masked exceptions (on the test host,
`MXCSR & 0xffc0 == 0x1f80`, including DAZ and FTZ off). There is no
run-time control change. The pass excludes fast math, strict FP, operand
bundles, `musttail` and `!fpmath`. Both BF16 passes also [decline
software floating point](../llvm/HardwareFP.h), even with `+fma`.
The elementwise pass handles scalars and fixed vectors
of 1–16, 32 and 64 lanes. Where a defined operand is not guaranteed, it
freezes its integer representation once before widening. This avoids
introducing the [problematic BF16 freeze](odd.md#a-failure-after-correct-ir)
and permits a single choice of addend across uses.

Both passes decline a one-lane `<1 x bfloat>` FMA when an operand would need
that freeze, as a plain load does. LLVM without the pass still flushes
subnormals there, so the result stays wrong. See the
[reproducer](compiler-audit.md#bf16-loads-that-llvm-flushes).

The pass emits the final shift and truncation **without** the NaN select.
The [LLVM 23 rules](https://github.com/llvm/llvm-project/blob/llvmorg-23.1.5/llvm/docs/LangRef.md#L4222-L4271)
allow a preferred NaN or an input NaN with its payload unchanged, with
or without quieting and with either sign. There are no extra payloads on
x86. Widening by integer shift makes the low 16 bits zero in all these
cases. [BFOne.transfer, aligned and ir_correct](../AsIf/Optimizations/BFOne/LLVM.lean)
prove that every such choice passes through the integer bias and yields
an allowed BF16 choice. This includes unchanged signaling NaNs: an IR
result of `7f810000` can give `7f81` when that NaN came from an operand.
The x86 hardware tests require quiet results. An arbitrary NaN such as
`7fffffff` would make the branch-free formula unsound: it could give
`8000` with a zero addend. It cannot arise under the stated IR contract.

### Checking the actual row

The [row experiment](../experiments/odd/bfone.mk) compiles
[`__builtin_elementwise_fma`](../experiments/odd/rows.c) twice, targeting
`x86-64-v3` and `znver5`. Both variants run on the same Ryzen. Front-end
flags: `-O3 -fno-fast-math -ffp-contract=off -fno-lto -fno-math-errno
-fPIC -Xclang -disable-llvm-passes`, then `function(sroa,instnamer)` in
`opt`. For each target compare:

1. `stock`: `default<O3>` and `instnamer`.
2. `late`: apply the pass to `stock`, immediately before `llc`.
3. `opt`: apply the pass to the scalar loop **before** `default<O3>`.

All use `llc -O3 -relocation-model=pic -filetype=obj`. A fifth transformed
row, `bfone`, uses the original [odd study](odd.md#llvm-and-x86-checks)
native `stock` input with `instnamer` and late lowering. The build checks
the disassemblies. On v3, stock contains scalar FMAs and calls
`__truncsfbf2`; late removes the calls but stays scalar. Early lowering
enables 16-element vector iterations with two YMM FMAs. On Zen 5, both
transformed rows have 32-element vector iterations with two ZMM FMAs.
The two early loops also have four-element and scalar tails.

```sh
make check replay bfone-replay bfone-shapes
make bfone-native bfone-ubsan bfone-isa
```

The [reflection test](../tests/llvm/bfone.py) runs `opt` on 37 functions
(465 lanes), with and without `noundef`, checks the same arithmetic
under both feature sets, rejects 19 unsupported cases, and has four
kernel-checked counterexamples to altered constants or predicates. It
also reproduces all 12 `opt` steps byte for byte from the existing input
IR. For the direct substitutions it checks the surrounding function
bodies, ignoring predecessor comments and restoring SSA result names.
For the two early rows after vectorization it checks the operand bases,
common index and the instructions between the three loaded values and
the stored value. This covers 13 direct substitutions and six post-O3
sites, 139 lanes in total, with 16 rejected mutations.

The generated Lean statements check the reflected lane expressions by
definitional equality. [BFOne.optimized_correct](../AsIf/Optimizations/BFOne/Vector.lean)
also discharges the five unsigned no-wrap obligations in each optimized
lane (three shifts, add and truncation), including when the wide result
is a NaN. `bfone-replay` replays both generated modules with a fresh
kernel. The [reimport audit](../tests/llvm/AuditBFOne.lean) requires the
named direct and optimized statements, the mutation witnesses and
their generated helpers in the right modules. It reruns the project
axiom check for these declarations before replay. The parser, mapping
to LLVM, poison and undef semantics, loop
control, pointer arithmetic, aliasing, scheduling and backend remain
outside these lane proofs.

### Rounding twice as many lanes per vector

The [packed controls](../experiments/odd/packed.c) load adjacent BF16 pairs
as 32-bit words. Shift the even elements up by 16 bits and clear the low
bits to isolate the odd elements. Compute two independent vector FMAs.
Reassemble two vectors in input order: the high halfwords `H` of all
the results, and their low halfwords `L`. Now each comparison handles
16 lanes on AVX2 or 32 on AVX-512BW.

* The signed difference `(H & 32767) - (c & 32767)` fits in 16 bits.
  Test it against 2047 and require nonzero addend magnitude.
* Choose `~(H ^ c)` when that test succeeds, `H << 15` otherwise.
  Replicating its sign bit gives the signed threshold `-1` or `0`.
  Increment `H` when `L` with its sign bit flipped exceeds that threshold
  in signed order. Only `L = 0x8000` can distinguish the thresholds.
* `pack` always uses this rule. `test` first checks the entire block for
  such a low half. With none, it just adds the top bit of `L` to `H`.
  `dual` on Zen uses the same arrangement, with a pair of directed FMAs
  per lane and the [odd endpoint](odd.md) followed by ordinary rounding.

[`Packed.block_correct`](../AsIf/Optimizations/BFOne/Packed.lean)
establishes the result of `pack` and `test` on defined words for any
number of pairs. It covers little-endian lane splitting, reassembly,
the block-wide decision and the same NaN choices as `ir_correct`. The
theorem for a lane does not constrain the contents of other lanes.
AVX-512 masks tails; AVX2 repeats the last 16 elements when a full
block fits and uses the original 32-bit correction formula on shorter
rows. Clang also vectorizes part of this short loop. The memory
traversal, compiled instructions, Clang vector extensions and `dual`
control are tested separately.

### Interleaved LLVM pass

`as-if-bfpack` selects the same unconditional packed arithmetic for
little-endian vectors of 8, 16, 32 or 64 elements. It uses `as-if-bfone`
arithmetic for scalars and the other supported widths. Freeze each
potentially undefined input **before** joining neighboring halfwords:
poison in one element of a bitcast pair could otherwise affect its
defined neighbor.

The [paired expression checker](../tests/llvm/bfpack.py) recognizes
two lane counts, `N` for the 16-bit words and `N/2` for the 32-bit
words and FMAs. It allows only the original halfword inputs as sources
for the widening bitcasts. Each pair has two independently chosen FMA
NaN results. [`Packed.pair_correct` and `combined_correct`](../AsIf/Optimizations/BFOne/Packed.lean)
check the reflected expression at either lane index, directly after
substitution and after `instcombine`. This includes the latter's two
`or disjoint` flags, `sub nsw`, reordered XOR and sign-bit flip. The
same evidence limits apply as for the elementwise checks.

* The fixture test again checks 37 functions, 465 lanes, 19 refusals
  and four kernel-checked counterexamples, this time including mutations
  to the signed comparison and the addend-distance test. All 37
  functions are left unchanged under a big-endian layout.
* On v3, `force` adds `-force-vector-width=16` to the stock `opt`
  command. It gives a 16-lane site and a scalar tail. `vec` runs the
  elementwise pass on that IR. On Zen 5 use ordinary stock IR (32 lanes,
  four lanes, scalar). On both targets `words` runs `as-if-bfpack` on
  the vectorized input and `clean` adds one `instcombine` after it.
  The checker reproduces six more `opt` outputs byte for byte, reflects
  five direct and five combined sites (108 lanes), checks both `vec`
  sites and rejects 26 altered rows. `bfone-replay` also runs the fresh
  kernel on `CheckBFPack` and `CheckBFPackRow`.

### A BF16 load can change bits even with an integer freeze

On v3, `words` has two YMM FMAs per 16 results but also **48 calls** to
`__truncsfbf2` per vector iteration, one per input word. `clean` lets
LLVM retype the loads and stores as integers; its row shrinks from
2,615 to 447 bytes with no calls. The corresponding Zen 5 sizes are
682 and 695 bytes, both free of calls.

`make bfloat-load` isolates an effect hidden by the permissive arithmetic
NaN contract. The [reduction](../tests/llvm/bfloat-load.ll) loads
`<16 x bfloat>`, bitcasts to `<16 x i16>`, freezes that integer vector,
stores it and also stores the paired words with one bit toggled. There
are no BF16 inserts or FP arithmetic. [Defined bits should survive](odd.md#a-failure-after-correct-ir).
With `llc -O3 -mcpu=x86-64-v3`, 16 conversion calls quiet all 126
signaling NaNs in **each** lane, including `7f81 → 7fc1` in the direct
copy. The [test](../tests/llvm/bfloat-load.c) also undoes the XOR and
checks that the second output matches the first. Removing the freeze,
loading integers, adding `instcombine` or targeting `znver5` each
preserved all 65,536 words at every position. These are observations
on LLVM 23.1.5 and the linked runtime on `z`. The workaround has only
been checked for these pipelines.

### Native controls

* For each pass two separate memory-ABI caller builds each passed 477,184
  triples across 38 [functions](../tests/llvm/odd_shapes.c).
* The [row test](../tests/llvm/bfone.c) compared 8,804,560 triples per
  row against the integer oracle, then 470,470 additional triples with
  zero or one possible midpoint per row. The ten BFOne and BFPack
  transformed rows and all eleven exact controls passed. V3 stock and
  `force` each differed on 104,904 and Zen stock
  on 738,358 triples. The former matched gradual double rounding, the
  latter additionally flushed exponent-zero binary32 results. Each
  row also ran lengths 0–257 with 16 combinations of guard placement,
  read-only inputs, two output canaries and MXCSR checks (198,144 calls
  in each build). The UBSan build
  instruments the test driver, packed and TwoSum controls; separately
  compiled LLVM objects and the original odd controls execute unchanged.
* `bfone-isa` sends 16,384 observations from that driver to
  [Lean](../tests/isa/BFOne.lean). The separately computed binary32 FMA,
  15 compiled row outputs and integer oracle all matched, with 535 NaNs
  and 1,155 corrections to gradual double rounding. This compares results;
  it does not decode the instructions or inspect internal registers.
* The independent [TwoSum controls](../experiments/odd/twosum.c) use
  packed binary64 arithmetic (four or eight lanes). They retain the
  exact product and addition residual, adjust an even inexact sum to
  the adjacent odd double toward the exact sum and narrow directly to
  BF16. Adding `2^-81` to tiny magnitudes exposes the subnormal code
  using binary64 spacing `2^-133`. These are local implementations of
  a related method, with separate tests. No CUDA headers or CCCL
  binaries are used.

Selected SHA-256 values on `z`, LLVM 23.1.5:

```text
50b76053765e0b0fbaeb644528edd4286ffc0f5ba02f781383b40c8bc380e894  build/bfone-v3-init.ll
036b02bbabdb2fbc9ad8f124c866f6fa27910fb4b846b1cd8f50fb384057bf6f  build/bfone-zen-init.ll
154ca146c097cad8101c1e85a1c30d369bd90c7624f53b3458d345587012e635  build/bfone-v3-opt.ll
262d5f2425ab28c3ab8909037d9309b8bba0a46e560932229394e83c35792feb  build/bfone-zen-opt.ll
f514644697fcb7c67fac3b668de59095942473bd35ff28cec5245856756dd683  build/CheckBFOne.lean
3ff7f8359300d9d84d8c1203f699808f78c337369bc93456ccd845925d87bbff  build/CheckBFOneRow.lean
62a9ac8225df84a2119964a41eeb49763d737a3d13d335542cc78b9275b727ef  build/bfone-v3-packed.o
dd725ed68b1340f6a14b026ebd8cca0da0d8e76a37ecb60a89098164514b584b  build/bfone-zen-packed.o
d99e75021bbb4719b5771348d910fa97754879a2d9b337b9a084fd4f5ccc9580  build/bfone-v3-words.ll
d674ca6507ada0e35ac00b8a893cceacf4422ffe00a21b08cbaa58cf5f40b3c2  build/bfone-v3-clean.ll
7616e213362827901cbf392884dc9f0d26ee7d2febd326dbc2ebced2c7f600a0  build/bfone-zen-words.ll
a38182108229ebb466e974e6057b17d5704702b820b67b5a3c9ebac65098d0ce  build/bfone-zen-clean.ll
089b917c022dc8c62fb57167ac5f6ecf138056aa4b43bbc414d571e56573629f  build/CheckBFPack.lean
ee53c9649337b6a2588c258478b654813e634507759ef51631e63a04c9ba9472  build/CheckBFPackRow.lean
329cfd20dc33a99438ac237f0bac7211b6f2c9bf4f6101ccf9c7228858ef73e4  tests/llvm/bfloat-load.ll
6479de35fa18b807e5d1e858e7b3499bde2fdc56acd8a2362411b31b2c4a1ef0  ./build/test-bfone --emit
```
