# Correctly rounded half and BF16 FMA

The inputs and the output are all in the same narrow format. Compute
`a*b+c` with one final nearest-even rounding. A conversion to binary32,
a single binary32 FMA and a conversion back can round twice. This
affects even [normal BF16 inputs](chains.md#what-the-machine-did).

| Format | `a`, `b`, `c` (hex words) | Exact FMA | Via nearest binary32 |
| --- | --- | ---: | ---: |
| binary16 | `6e00 3c03 0400` | `6e05` | `6e04` |
| BF16 | `3fc0 3f83 1780` | `3fc5` | `3fc4` |

The second case also fails through binary64. Both witnesses are
[kernel reductions](../AsIf/Optimizations/OddBits.lean) of the same
arithmetic definitions used for the general theorem.

## Algorithm

Widen the inputs exactly, then compute two binary32 results, with
rounding directions specified **on the instructions**:

```
l = fma_down(a, b, c)
u = fma_up(a, b, c)
t = (bits(l) & 1) ? l : u
return narrow_nearest_even(t)
```

The two instructions can execute independently. If the result is
inexact, one endpoint has an odd low bit. The choice of that endpoint
preserves whether the exact answer is below, at or above every even
binary32 point. All narrow rounding midpoints are such points. An
exactly representable result passes through unchanged. On exact
cancellation both zero encodings are even, so the selector takes the
upward result, with the right sign for nearest rounding. Reversing
the choice at this tie would return −0 for `1*1−1`.

## What Lean checks

* [Odd.round_odd](../AsIf/Float/Odd.lean) works on the squared
  subnormal grid of the narrow format. `Extension` requires at least
  two spare bits of precision, at least two at the subnormal end, and
  room for the virtual successor of the largest finite narrow number.
  It also checks parity conditions. The wide exponent range is finite.
  Beyond the wide finite range the odd endpoint is the largest finite
  value; it lies above the final narrow midpoint, so narrowing overflows
  correctly even for BF16.
* [Odd.correct](../AsIf/Optimizations/OddFMA.lean) composes the grid
  theorem with signed multiplication and addition, exact widening, the
  two directed roundings and final conversion. It covers infinity,
  invalid operations, cancellation, signed zeros and gradual underflow.
* [Odd.half_correct and Odd.bfloat_correct](../AsIf/Optimizations/OddBits.lean)
  use 16-bit inputs, a binary32 low-bit test and independent choices of
  the two intermediate NaNs. The half theorem uses the mathematical
  widening and narrowing conversions. The BF16 theorem derives widening
  by a 16-bit shift and narrowing by the [corrected x86 instruction](bf16.md).

For every input triple the observation includes all non-NaN output
bits and the classification of a NaN result. The final NaN parameter
in the reference FMA stands for a chosen NaN encoding. The BF16
conversion produces a quiet one. Provenance of a propagated payload,
the full LLVM NaN rules, flags, traps and `errno` are outside these
theorems. `make check replay` runs the dependency audit and fresh
kernel replay. An instruction model still needs testing against the
machine that executes it.

## Prior work

Round to odd and the double-rounding result are established. See
Boldo and Melquiond, [*When double rounding is odd*](https://guillaume.melquiond.fr/doc/05-imacs17_1-article.pdf),
Algorithm 1, and [*Emulation of a FMA and Correctly Rounded Sums*](https://doi.org/10.1109/TC.2007.70819),
[§III, Theorem 3](https://guillaume.melquiond.fr/doc/08-tc.pdf), including
their Coq verification. Their result on real numbers leaves overflow
to the implementation. The directed pair with the same zero-sign
choice was proposed for **scalar RISC-V half** in
[LLVM #242901](https://github.com/llvm/llvm-project/pull/242901)
(closed without merge). We use it for x86 vector lanes and account for
the BF16 converter's treatment of subnormals.

LLVM [#98389](https://github.com/llvm/llvm-project/issues/98389) and
[#171904](https://github.com/llvm/llvm-project/pull/171904) explain the
half promotion to binary64. The cheaper binary32 promotion for
[approximate vector FMA](https://github.com/llvm/llvm-project/pull/235208)
requires `afn`. Related RISC-V proposals
[#244056](https://github.com/llvm/llvm-project/pull/244056) and
[#245998](https://github.com/llvm/llvm-project/pull/245998) address
exact vector half FMA with and without vector binary64.
