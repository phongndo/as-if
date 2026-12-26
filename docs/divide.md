# Comparing a rounded quotient without division

`RN(x/y) > c` occurs in threshold tests such as intersection over union.
Both operands vary. The strict comparison is ordered: a NaN returns
false. Assume binary arithmetic, round to nearest with ties to even,
gradual underflow, and no observation of exceptions or of the quotient
itself. The rules below allow **every input word**, including NaNs,
signed zeros and infinities. The threshold must be positive, finite and
normal. Each implementation has further format or exponent restrictions
below. Here `p` denotes precision including the implicit leading bit.

The absence of ties is [prior work](#rules), and the rewrite follows from it
directly. This page adds the rules for all input words, their Lean proofs
and opt-in LLVM passes. A search found no fold of a variable `x/y > c` in
LLVM or GCC. The passes [decline `<1 x bfloat>`](#where-this-applies).

[Measured throughput and regressions](quotient-results.md) compare with
Clang's vector division at both comparison precisions and with masked
AVX-512 controls. Rows of 7 pairs lose, and streams from memory gain nothing.

In binary32, take `x = 0x3eaaab47`, `y = 0x3f8e3965` and
`c = 0x3e99999a` (`0.3f`). The rounded quotient equals `c`, so the test
is false. `RN(y*c) = 0x3eaaab46` is one step below `x`, so moving the
denominator across the comparison gives a false positive. Even at
`c = 0.5`, `x = 2u, y = 3u` with `u` the smallest positive subnormal
gives a false negative: `RN(y*0.5) = 2u`.

## Rules

Use `a = bitcast(bits(x) XOR (bits(y) AND sign_mask))` and `b = abs(y)`.
This moves the sign of `y` to `x`, including when `y` is negative zero.

* For `c = 2⁻ᵏ`, `k ≥ 0`, compare `RN(a * 2ᵏ) > b`. At `1` no
  multiplication is needed. At `0.5` the scale is an exact doubling
  up to overflow.
* Otherwise, let `m = (c + next(c))/2` **exactly**. Widen both operands,
  then compare `widen(a) > widen(b) * m`. At the largest finite `c`,
  use the next power of two as the virtual neighbor. The midpoint and
  the product with every finite `b` are representable. Binary32 suffices
  for binary16 inputs; binary64 suffices for binary32 and BF16.

For finite nonzero `b` and nonnegative finite `a`, the rounding boundary
is `b*m`. A tie would force the odd factor `2M+1` of the midpoint, where
`M` is the integer significand of `c`, to divide the significand of `a`.
That numerator is nonzero and has at most `p` bits; the odd factor has
`p+1`. At a subnormal threshold this argument fails. For example,
`RN(3u/2) = 2u` is strictly above `u` even though the exact quotient is
the midpoint. The no-tie property is established prior work:
[Jeannerod, Louvet, Muller and Panhaleux, §6.1, Corollary 1](https://doi.org/10.1109/TC.2010.144)
discuss its relation to Markstein's Theorem 8.4 and the precision and
underflow restrictions.

For the first rule, upward scaling preserves the grid if exponents are
unbounded. Every grid point above `b` exceeds `b * (1 + 2⁻ᵖ)` by the
spacing bound. This is precisely the relative midpoint offset at a normal
power of two. Overflow of the scaled numerator still beats every finite
`b`. For the second rule the product needs at most `2p+1` bits, including
the extra midpoint bit, and the wider format must cover both exponent
extremes. Neither rule assumes the operands are normal.

Zero over zero and infinity over infinity fail the strict test. A finite
nonzero value over signed zero passes exactly when the signs agree.
Anything over an infinite denominator fails. NaNs stay unordered; the
sign of a NaN is immaterial. These cases also explain the need for
care when deriving other predicates by negation.

## A same-precision FMA, including binary64

There is a third option on hardware with fused multiply-add. Write a
normal threshold as `c = M · 2^e`, with `2^(p−1) ≤ M < 2^p`, and
let `k = 1 − e`, `C = 2M`. Its exact upper midpoint is
`(C + 1) · 2^(-k)`. `C` is representable even though `C + 1` is too
wide. For `0 ≤ k ≤ bias − 1`, prepare the following two numbers:

```
if b < t:   u = RN(a * 2^k);   v = b
else:       u = a;             v = RN(b * 2^(-k))
return RN(fma(-C, v, u)) > v
```

`RN(fma(...))` denotes one rounding of `u − C·v`, with no intermediate
rounding of the product. For the split, compare magnitude **words**;
`t` can be any power of two from `min_normal · 2^k` through `1`.
The range of unbiased exponents of `c` is [−102, 24] for binary32
and [−969, 53] for binary64. For `0.3` in binary64, `k = 55`.
Neither the setup nor the decision needs arithmetic wider than binary64. In `Residual.Layout` the parameter named `p` counts just
the fraction bits, one less than the precision used here.

For finite positive values compare the exact `u` with `(C+1)·v`.
If `u` is larger, its grid spacing is a multiple of the spacing at
`v`. The positive gap `u − (C+1)·v` is therefore at least one full
step at `v`. The exact residual `u − C·v` is at least `next(v)` and
remains strictly above `v` after rounding. In the other direction
monotonicity suffices. This argument also works in subnormal units.
The large-divisor branch scales `b` exactly. In the small-divisor
branch, an overflow of a positive scaled numerator still gives a true
decision because `(C+1)·t` fits below or at the virtual overflow neighbor.

Two binary32 cases at `c = 0x3e99999a` illustrate why this matters:

* `x = 1, y = 3` as **words**. The quotient passes. Comparing the
  unscaled fused residual with the product of the divisor and half an
  ulp fails: both round to zero.
* `x = 0x7e000000, y = 0x7f000000`. The quotient is `0.25`. Always
  scaling up the numerator produces infinity and the wrong answer.

### Subtracting from the exponent

For `bits(b) ≥ bits(t)`, a second implementation uses

```
RN(fma(-c, b, a)) > bitcast(bits(b) − (k << (p−1)))
```

At a finite `b`, the right operand is exactly `b · 2^(-k)` and the
unrounded product `c · b` is unchanged. The subtraction can execute
independently of the FMA. At `b = +∞` or NaN the subtraction can
produce a finite number; **it does not implement floating-point
scaling there**. The FMA still uses the original `b`. Its result is
−∞ or NaN, so the ordered comparison is false for any right operand.
For small divisors use the previous numerator-scaling branch. An
alternative is to execute the original division on a whole SIMD group
if any lane fails the guard.

Residual tests against half an ulp times the divisor have a history in
division correction. For example, [Dutton et al., §4, Algorithms 1–2](https://arxiv.org/html/2404.00387)
use a bounded quotient estimate and additional precision; §2 excludes
subnormals. Here only the comparison survives, with arbitrary dividend
and divisor words and a restricted range of threshold exponents.

## A wider runtime threshold

In `(double)(x / y) > threshold`, let `x` and `y` be binary32 and
`threshold` binary64. Division rounds **before** promotion. With
`x = 3`, `y = 10`, `threshold = 0.3`, the test passes: the quotient
rounds to `0x3e99999a`, just above the double. Converting the threshold
to the nearest float gives equality and loses the decision. Computing
the quotient in double would also give equality.

For `2⁻¹²⁶ ≤ threshold < 2¹²⁸`, compute the following once, using
the unsigned binary64 word `u`:

```
c = (u >> 29) - 0x1c0000000
m = ((u >> 29) << 29) + 0x10000000
```

`c` encodes the largest binary32 value at or below the threshold.
The quotient is a binary32 word, so comparing it directly with `c`
preserves the strict decision. For `0.3` this gives `0x3e999999`.
`m` is the binary64 word at the exact midpoint **above `c`**, ready
for the wider product. The upper bound on the interval is the virtual
power of two beyond the largest finite binary32 number. In particular
the power rule at `0.5` works throughout `[0.5, 0.5 + 2⁻²⁴)`. Outside
the supported interval keep the source comparison, including for NaNs.

If the divisor is itself a rounded difference `RN(y-x)` and the dividend
is `x`, two cutoffs allow [fusing the subtraction and division](difference.md).
At `0.5` or `1`, a single FMA and ordered tests work for either sign,
including the case where the difference is exactly zero.

## Proof and replay

* [Division.lean](../AsIf/Float/Division.lean) defines division on words
  using exact integer ratios in subnormal units, then proves `no_tie`,
  `normal_gt` and `source`. The signed-zero and invalid cases precede
  the rational rounding step.
* [Divide.lean](../AsIf/Optimizations/Divide.lean) proves `power_correct`
  for any checked `Power` certificate. `transfer_eq` verifies the actual
  `BitVec` sign operations.
* [DivideWide.lean](../AsIf/Optimizations/DivideWide.lean) checks three
  concrete widening relations. `product_repr` bounds both precision and
  exponents, `wide_mul` verifies the rounded operation, and `wide_correct`
  composes the result. `Boundary` checks a proposed midpoint against
  adjacent source words. `naive_product`, `wrong_direction` and
  `subnormal_tie` check the counterexamples by kernel reduction.
* [DivideResidual.lean](../AsIf/Optimizations/DivideResidual.lean)
  proves the gap and rounded residual tests, establishes exact downward
  scaling and the overflow case, and constructs a `Plan` in `make`.
  `Layout` is checked for binary16, BF16, binary32 and binary64.
  `correct` covers the branch form; `selects_correct` allows computing
  both products before selecting the FMA operands. `underflow` and
  `overestimate` check the two failures above.
* [DivideGuard.lean](../AsIf/Optimizations/DivideGuard.lean) proves
  the shifted value in `lower_bits` and the exceptional case in
  `nonfinite`. `guarded` verifies the direct expression with a tested
  divisor. `mixed_correct` verifies the total version with selects,
  including a wrapping word subtraction on the unselected side.
* [DividePromote.lean](../AsIf/Optimizations/DividePromote.lean)
  proves `floor_gt` for arbitrary narrow result words and `correct`
  for the wider product, with layouts for binary16→binary32 and both
  BF16 and binary32→binary64. `binary32` uses the actual fixed-width
  shifts, addition and guard and covers every pair of 32-bit operands
  and every 64-bit threshold, with source fallback. `floor32_gt`
  covers the subtraction and truncation; `half_interval` proves the
  doubling path. `three_tenths` checks the threshold counterexample.

Run `make check replay` in the pinned shell. The comparison proofs admit
independent arbitrary NaN results at each operation. Their observable is
one Boolean. They do not prove compiler matching, code generation, hardware
conformance, or a performance benefit.

## LLVM 23 experiment

`opt -load-pass-plugin=build/AsIf.so -passes=as-if-divide -verify-each`
opts into [the lowering](../llvm/Divide.h). It consumes a single-use `fdiv`
and a constant or fixed-length vector splat. It handles `ogt` and `oge`,
their unordered complements, and the four swapped forms. An inclusive
boundary uses the previous magnitude word before checking applicability;
`oge +inf` on a binary32 quotient compared in binary32 can thus use
the overflow midpoint. Following promotion to binary64 this particular
constant fails the range guard. The pass leaves fast-math
flags, `!fpmath`, strict functions, non-IEEE denormal modes, unsupported
constants, predications and scalable vectors alone. For binary16 and BF16
it also requires an IEEE binary32 denormal mode in case legalization
introduces binary32 operations. It freezes a possibly
undefined divisor's integer representation before duplicating it. The
signed numerator is only read once in the power and widening rules.

At ordinary powers at or below one, binary16, binary32 and binary64
use scaling. Other binary16/32 cases use a wider product. BF16 always
uses the wide path to avoid introducing BF16 arithmetic that may
[flush subnormals during legalization](odd.md). The midpoint calculation
in APFloat adds `2^(ilogb(c) − p)` after widening. Integer bit operations
take place at the original width. This is a numerical experiment without
a target cost model.

```
make check replay divide-native
```

* [The reflection test](../tests/llvm/divide.py) emits 1,056 functions,
  including scalar, 128-bit and 512-bit inputs. `opt` emits 10,832 lanes
  in 352 distinct lane expressions. The parser accepts only operations
  on the same lane and uniform constants. LLVM decodes its printed FP
  constants back to words. Lean checks each `Power` or `Boundary` and
  matches the expression by definitional equality.
  [DivideCheck.lean](../AsIf/Optimizations/DivideCheck.lean) connects
  the comparison and predicate orientation to the original `fcmp` mask.
  The kernel also rejects the intended equivalences by counterexample
  when a divisor sign is dropped or when the midpoint is replaced by
  `widen(0.3f)`. Another 34 cases require unchanged IR. The parser
  and the link to the LLVM specification remain outside the theorem.
  [Alive2](refinement.md) checks `undef` and poison for some thresholds.
* `make divide-isa` checks [integer quotient and remainder rounding](../tests/llvm/divide_oracle.h)
  and multiplication against Lean on 16,384 pairs across all four
  formats, with an additional x86 hardware quotient on the 8,192
  binary32/64 pairs. Compare all non-NaN bits and NaN classification.
* `make promote-isa` (also part of `divide-isa`) compares the
  [hardware observations](../tests/isa/promote.c) with
  [Lean](../tests/isa/Promote.lean) on 16,384 triples. This includes
  9,951 fast paths with a checked floor, midpoint and product. An
  integer oracle separately normalizes and promotes the rounded
  quotient. `make promote-all` on z passed both endpoints and the
  midpoint of **all 2,130,706,432** intervals of positive normal float
  cutoffs. The independent endpoints use hardware conversion and the
  midpoint uses a double average. This sweep checks setup, not the
  Cartesian product of operands.
* `make divide-native` uses `llc -O3 -mtriple=x86_64-unknown-linux-gnu
  -mcpu=native -relocation-model=pic` on both fixture files. [Separate
  callers](../tests/llvm/divide_native.py) collect a byte of eight predicate
  results per lane. [On z](../tests/llvm/divide_native.c), both arms
  agreed with the integer oracle for all 34,603,008 pair/shape observations
  (132 shapes, 262,144 pairs each, repeated across widths). The corpus
  includes a 32×32 exceptional grid, every binary16 and BF16 encoding in
  both positions, and neighborhoods of rounded products. This is a sample
  of the Cartesian product. An additional UBSan build of the C driver
  passed.
  The original run left signed overflow unchecked. Nix's Clang passes `-fwrapv`,
  which [hides it from UBSan](compiler-audit.md).
  LLVM 23.1.5 issued 1,248 static `vdiv*` instructions in stock
  and zero in the transformed object. ELF `.text` grew from 60,411 to
  93,440 bytes across these separate functions. No timing is inferred.

Reproduction hashes (SHA-256, Ryzen 9 9950X):

| `build/` file | Digest |
|---|---|
| `divide-fixture.ll` | `cddc539ba636beb046060c84b7223c8c36b62c19af2a95eabca42c41a5f7131a` |
| `divide-fixture.after.ll` | `8d6aebb5b02bf358f60701df0fc26aa8df51a77c8aaf0b0d78bbf8a0fa640b4d` |
| `CheckDivide.lean` | `461af697f63b37a9da2f4fe4c98e9ab326de0f1f7424f9397593e294ffe59530` |
| `divide-stock.o` | `fcaafa86c84118bda5af4d9dfffbb7c35aa9506c8c4a0fbba2ad3c84d0c436f7` |
| `divide-opt.o` | `cdab980973ad6eb842a612cd45364cc8da35762f5edca904c4cc906208f34e80` |

### Same-precision lowering

`-passes=as-if-divide-fma` accepts binary32 and binary64. It retains
the cheap power rule at and below one. Otherwise it checks the exponent
range above, uses the lowest allowed split, and emits a magnitude-word
comparison, two products, two selects, `llvm.fma` and an ordered
comparison. It freezes each possibly undefined input before duplication.
[The scalar choice proof](refinement.md#when-a-second-freeze-changes-the-result)
also checks a variant of each residual strategy that takes the sign
and magnitude from different reads. Its validity depends on the set
of permitted denominators.

`as-if-divide` can run afterwards on any remaining supported divisions.
Neither pass changes the function's FP environment. Exception status and
traps remain outside the contract.

`make check replay divide-native` additionally covers:

* 768 residual fixtures with 4,096 lanes and 256 distinct reflected
  expressions. The kernel checks `Plan` for the constants recovered from
  IR and `selects_correct` for the operands actually used. Three corrupted
  expressions force one of the two branches or change the coefficient.
  There are 37 refusal tests and four checks of the unchanged power path.
* [16,384 hardware observations](../tests/isa/Residual.lean), varying
  the threshold across every admitted exponent at each width. Check
  [plan constants](../experiments/divide/plan.h), **both** products
  including the unselected one, the fused result, the source division
  and the Boolean, allowing different NaN payloads. The integer quotient
  oracle also checks the decision.
* 25,165,824 pair/shape observations on the compiled stock and rewritten
  functions (96 shapes, eight predicates each), including neighborhoods
  of the magnitude split and both counterexamples. A separate build
  with `-fsanitize=undefined -fno-sanitize-recover=all` on the C caller
  passed.
  In this second set of standalone functions 768 `vdiv*` instructions
  became 768 `vfmadd*` instructions plus scaling and selection. There
  were no calls or precision conversions in the replacement. ELF `.text`
  grew from **20,475 to 67,061 bytes**.

| `build/` file | SHA-256 on z |
|---|---|
| `residual-fixture.ll` | `3316dcee6814bbf4a194918ba6c6f379b83485d020d1b15e88dd29200fbf8558` |
| `residual-fixture.after.ll` | `59cc588c221b8aa9d391d914c9760dfa0c35e7ba376bc2442f01411bb516f370` |
| `CheckResidual.lean` | `d2ddd115e0a6d18e75eaa615c9392e6fdb768c12a9f7dc6a74c1e936c0d9ee11` |
| `residual-stock.o` | `f7a6bf57e8aaf032bd16fea00ccc94d057f50065fdd572b3319c18e2d8d49882` |
| `residual-opt.o` | `f5cbe27d44045d7d1b1ec023b4109c8db85a9b067d76cacffe2d4d73b222d990` |

### Mixed integer and floating-point lowering

`-passes=as-if-divide-bits` has the same domain as `as-if-divide-fma`
and shares its cheap power path. In the other cases it selects the
coefficient `−C` or `−c`, the scaled or original numerator, and the
original or shifted comparison word. It leaves both wrap flags off
the integer subtraction. The same `make check replay divide-native`
run checks another 768 fixtures (4,096 lanes, 256 distinct expressions)
with `mixed_correct`, three corruptions including a wrong exponent
delta, 37 refusals and the four power-path controls. The compiled
experiment shares byte-identical stock IR, object, callers and inputs
with the residual experiment. All 25,165,824 observations matched;
the C caller also passed under UBSan. There were 768 fused instructions
and no divides, precision conversions or calls. ELF `.text` grew
further to **78,197 bytes**. The 16,384 hardware observations now also
check the raw modular subtraction, second fused result and decision.

| `build/` file | SHA-256 on z |
|---|---|
| `mixed-fixture.after.ll` | `592692dec84911dbd0a80ca30a69e67c5561517cd066bf4d5416202fdfd55f7e` |
| `CheckMixed.lean` | `9a3f25e58c47ae91a8ee948b98c30a8e9add3813697e963a224b6d4aa755f0b8` |
| `mixed-opt.o` | `80b226c3d16263ed539eea64c71246d051b507a6d9c2bcc4fff9ca403c0ecb63` |

### Promotion in LLVM

All three passes also recognize a single-use `fpext` from a binary32
division to a binary64 comparison. Both denormal modes must be IEEE.
For an inclusive predicate take the predecessor in **double**, then
floor the strict threshold. For example, `0.5f >= next64(0.5)` fails;
converting the right operand to float before taking its predecessor
would make it pass. `Promote.verified` connects the reflected result
to the original double predicate. The test harness proposes the float
word by bisection over integers, separately from the plugin's shift.

`make check replay divide-native` on z verified these additional fixtures:

| Rule | Programs / lanes | Distinct proofs | Refusals | Native pair/shape observations | Stock → replaced `.text` bytes |
|---|---:|---:|---:|---:|---:|
| Wider | 432 / 3,024 | 144 | 27 | 14,155,776 | 18,431 → 28,541 |
| FMA | 360 / 2,520 | 120 | 29 | 11,796,480 | 15,359 → 23,808 |
| Exponent subtraction | 360 / 2,520 | 120 | 29 | 11,796,480 | 15,359 → 26,496 |

All arms matched the integer quotient, independent binary64 promotion
and comparison. The same two shortcut counterexamples run per rule;
UBSan passed on the C callers. No replacement contained a divide. Each
same-precision object had 192 fused operations and zero precision
conversions; the other sites used powers. The wider set also includes
three thresholds outside the residual plan. SHA-256 of the stock IR:
`e0a5736163a1e87684c9ae08107a31e749f190f263283a27e87555f4cf74821d`
(wider), `b4130449eb6d53d540c95539b045b58e48edec789786f09c6e3b6d63bae42caf`
(both same-precision sets).

### Where this applies

The [torchvision CPU NMS loop](https://github.com/pytorch/vision/blob/4174d08e42fb04453a373a1208bb086913347adf/torchvision/csrc/ops/cpu/nms_kernel.cpp#L84-L89)
computes `inter / (iarea + areas[j] - inter)` and compares the result
with a **runtime double** threshold. Its float specialization can promote
the quotient before comparison. The constant-only rule does not match that source in general.

The nearest existing LLVM fold is [D51942](https://reviews.llvm.org/D51942),
which rewrites a constant divided by `x` and compared with zero. It needs
`ninf`.

The quotient passes decline a one-lane `<1 x bfloat>` division. The rewrite
freezes the divisor through an integer vector, and LLVM 23.1.5 lowers that
freeze through an instruction that flushes subnormals. Before this limit
`0x0001 / 0x0001 >= 0x3f81` returned true. See the
[reproducer](compiler-audit.md#bf16-loads-that-llvm-flushes). Scalar and
wider BF16 divisions still use the wide path.
