# Rounding a scaled pair of binary32 values

## A residual can change a subnormal tie

The contract in the inherited helper `asif_mc_scale_df_pow2` is a
single rounding of (h + l) · 2ᵏ, where the two binary32 inputs
represent an unevaluated sum. [The small test](../tests/oracle/scale_df.c)
refutes this even for normalized pairs of normal numbers. Copy the
test sources from `a540cfa4` to `75a79f76` and run on z with gradual underflow and
round-to-nearest ties-to-even.

```sh
clang -Ikernels/x86_64 -O2 -std=c11 -fno-fast-math -ffp-contract=off \
  -mfma tests/oracle/scale_df.c -lm -o build/scale-df
build/scale-df
```

| h | l | k | Exact magnitude in 2⁻¹⁴⁹ units | Got | Expected |
|---|---|---:|---|---|---|
| 1 | 2⁻²⁷ | −150 | 0.5 + 2⁻²⁸ | 00000000 | 00000001 |
| 1.5 | −2⁻²⁷ | −149 | 1.5 − 2⁻²⁷ | 00000002 | 00000001 |
| 2−2⁻²³ | −2⁻⁶⁰ | −127 | 2²³ − 0.5 − 2⁻³⁸ | 00800000 | 007fffff |

Both signs fail. The old code rounds the scaled high part to an integer,
then forms the residual by adding the low part to ±0.5 in binary32.
That addition loses the decisive bit. Setting l = 0 in these cases
gives genuine ties and the old branch gets them right.

The inherited helper also gives +∞ for 2⁻¹⁴⁹ scaled by 2²⁷⁶ (expected 2¹²⁷)
and −∞ for 2¹²⁷ scaled by 2⁻²⁵³ (expected 2⁻¹²⁶). The subnormal
decoder uses the raw zero exponent without normalizing the significand.
The split shift by −64 and −189 tries to construct an unrepresentable
second factor by shifting an unsigned exponent field, setting the sign bit.

## Independent sample

[The MPFR generator](../tests/oracle/scale_pairs.c) sums binary32
operands at 320 significant bits. Both are multiples of 2⁻¹⁴⁹ with
magnitude below 2¹²⁸. Thus even 278 bits suffice for the exact sum.
Scaling by the tested powers of two is exact in MPFR. Both steps
check that MPFR returned zero rounding error. Only conversion to
binary32 rounds. The 693,192 comparisons include repeated controls.
They span every finite exponent field at selected fractions, both
signs, cancellation, tiny nonzero residuals and shifts around the
normal, subnormal and overflow boundaries. SHA-256 of the input
and expected words is
`a3941904a73242952e324f11636e20c94850074a33b19677efeb166a4872fb77`.

At `75a79f76` the scalar tests on z and the M5 Pro each found
58,384 differences. The [Metal test](../tests/oracle/pairs.m) on
the M5 Pro found 61,537 with safe math and precise functions.
For instance even (2⁻¹⁴⁹ + 0) · 2⁰ returned zero on the GPU, consistent
with a flush in the initial renormalization. These are tests of the
helper with its own inputs. They establish no error rate or even
reachability for any particular public function.

## Replacement

[The corrected helper](../kernels/x86_64/math_core_cr.h) sorts by
magnitude and handles signed zero. Assume finite inputs, nearest-even
binary32 addition and subtraction with the indicated operation order,
and bit-preserving transfers between floats and integers. Exception
flags are outside the contract. For the exponent field e of the larger
magnitude the following choices put the FastTwoSum operations in a
range where even subnormal operands and residuals survive a backend
that flushes arithmetic results.

* Below 50, multiply both operands by 2⁶⁴ using only their bits.
  Even the smallest nonzero operand becomes 2⁻⁸⁵.
* At or above 50, if the smaller field is below 25, its magnitude
  is strictly below a quarter of one ulp of the larger. Even at a
  power of two it cannot affect the rounded high part. Keep its bits.
* Otherwise halve both if e is 254. Even a sum of two maximum finite
  operands then fits. The smaller adjusted field is at least 24.
  Its least bit therefore has exponent at least −126. Exact
  differences in this calculation are all multiples of that normal
  quantum. No nonzero subnormal arithmetic is needed.

Undo the common shift in the integer exponent. Saturate for overflow
or a shift beyond the smallest half step, testing k against the bounds
before adding to avoid signed overflow. Within the normal range the
rounded significand is unchanged. On the subnormal grid the final
integer rounding discards j bits. Compare the low j bits of the
significand with 2ʲ⁻¹. At equality use the sign of the residual
relative to the sign of the high part. Only a zero residual uses
the parity of the retained quotient.

All 693,192 comparisons passed on z, M5 Pro CPU and Metal with
the replacement. The small regression now also covers reversed
operand order, integer shift limits, cancellation to a subnormal
followed by scaling up, and a sum that would overflow before scaling
down. It passed on z with undefined behavior sanitization.
The compiler of that run was not recorded. Signed overflow counts as not tested: Nix's Clang
passes `-fwrapv` and its GCC `-fno-strict-overflow`, and both [hide it from UBSan](compiler-audit.md).
The
[filter audit](../tests/oracle/filters.py) additionally checks the
text of both scaling routines across C, Metal and generated CUDA after
normalizing the type names, CLZ intrinsic and CUDA annotations. This
is source evidence only for CUDA.

The ordinary scalar, AVX-512, M5 CPU, NEON and Metal tests still
agreed on the 181,582 pairs of the [targeted corpus](math-audit.md)
with SHA-256 `b75b613a4760f11a5f70e1cc9d3d6eaa7dfa692ee4ff06af298c66ce115233b1`.
Earlier exhaustive ledgers apply only to their recorded revisions.

## Why a sign suffices

[PairRound.round_shift](../AsIf/Optimizations/PairRound.lean) allows
a slightly inaccurate high significand m. Suppose the exact magnitude
z/d differs from m by strictly less than one, measured in units of
the last bit of m. The final step is 2b of these units, where b is
any positive integer. Its midpoint above integer output i is
2bi + b, itself an integer. Hence m and z/d must be on the same
side unless m equals that midpoint. In that case the direction
of z relative to dm suffices. The proof checks the strict and tie
cases at both adjacent cuts of the result, including zero and the
transition to the first normal value.

`PairRound.from_high` derives the hypothesis for the significand of
a finite result of nearest-even rounding, using the grid's half-ulp
bound. `vanish` covers shifts past the significand and `lost_ties`
checks the exact rational inputs and true ties in the table above.
The proof starts with the exact value and the direction of the
residual. It does not assume that C or Metal actually preserves it.

[`scale_spec`](../AsIf/MathCore/Scale.lean) connects a narrower case to
the [generated scalar helper](../AsIf/MathCore/Source.lean). It requires
finite inputs, `RN(h + l) = h`, an exponent field from 50 through 253 for
`h`, and a signed shift between −2³⁰ and 2³⁰ inclusive. The three
subnormal tie examples above satisfy those hypotheses. Reversing the
operands, starting with a subnormal high word or shifting by `INT_MIN`
can violate them. The [regression test](../tests/oracle/scale_df.c)
also exercises these cases. The theorem gives no general guarantee for
arbitrary helper calls or Metal execution.
