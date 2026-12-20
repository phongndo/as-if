# Rounding a scaled pair of binary32 values

## A residual can change a subnormal tie

The contract in the inherited helper `asif_mc_scale_df_pow2` is a
single rounding of (h + l) · 2ᵏ, where the two binary32 inputs
represent an unevaluated sum. [The small test](../tests/oracle/scale_df.c)
refutes this even for normalized pairs of normal numbers. Copy the
test sources to `75a79f76` and run on z with gradual underflow and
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

The same test gives +∞ for 2⁻¹⁴⁹ scaled by 2²⁷⁶ (expected 2¹²⁷)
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
