# Comparing a rounded quotient without division

`RN(x/y) > c` occurs in threshold tests such as intersection over union.
Both operands vary. The strict comparison is ordered: a NaN returns
false. Assume binary arithmetic, round to nearest with ties to even,
gradual underflow, and no observation of exceptions or of the quotient
itself. The rules below allow **every input word**, including NaNs,
signed zeros and infinities. The threshold is positive, finite and normal.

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
normal threshold as `c = M · 2^e`, with integer significand `M`, and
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
For `0.3` in binary64, `k = 55`. Neither the setup nor the decision
requires arithmetic wider than binary64.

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

Residual tests against half an ulp times the divisor have a history in
division correction. For example, [Dutton et al., §4, Algorithms 1–2](https://arxiv.org/html/2404.00387)
use a bounded quotient estimate and additional precision; §2 excludes
subnormals. Here only the comparison survives, with arbitrary dividend
and divisor words and a restricted range of threshold exponents.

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
`oge +inf` can thus use the overflow midpoint. The pass leaves fast-math
flags, `!fpmath`, strict functions, non-IEEE denormal modes, unsupported
constants, predications and scalable vectors alone. It freezes a possibly
undefined divisor's integer representation before duplicating it. The
signed numerator is only read once.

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
  `widen(0.3f)`. Another 32 cases require unchanged IR. The parser,
  `undef`/poison refinement and the link to the LLVM specification
  remain outside the theorem.
* `make divide-isa` checks [integer quotient and remainder rounding](../tests/llvm/divide_oracle.h)
  and multiplication against Lean on 16,384 pairs across all four
  formats, with an additional x86 hardware quotient on the 8,192
  binary32/64 pairs. Compare all non-NaN bits and NaN classification.
* `make divide-native` uses `llc -O3 -mtriple=x86_64-unknown-linux-gnu
  -mcpu=native -relocation-model=pic` on both fixture files. [Separate
  callers](../tests/llvm/divide_native.py) collect a byte of eight predicate
  results per lane. [On z](../tests/llvm/divide_native.c), both arms
  agreed with the integer oracle for all 34,603,008 pair/shape observations
  (132 shapes, 262,144 pairs each, repeated across widths). The corpus
  includes a 32×32 exceptional grid, every binary16 and BF16 encoding in
  both positions, and neighborhoods of rounded products. This is a sample
  of the Cartesian product. An additional UBSan build of the C driver
  passed. LLVM 23.1.5 issued 1,248 static `vdiv*` instructions in stock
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

### Where this applies

The [torchvision CPU NMS loop](https://github.com/pytorch/vision/blob/4174d08e42fb04453a373a1208bb086913347adf/torchvision/csrc/ops/cpu/nms_kernel.cpp#L84-L89)
computes `inter / (iarea + areas[j] - inter)` and compares the result
with a **runtime double** threshold. Its float specialization can promote
the quotient before comparison. The current constant-only rule does not
match that source in general. [LLVM D51942](https://reviews.llvm.org/D51942)
is related work on a constant numerator compared with zero.
