# When widening a two-dimensional norm loses the last bit

[Distance study](hypot.md) · [All widened midpoint cases](norm-cells.md) · [Reproducer](../tests/kernels/hypot_widen.c)

Computing a binary32 norm in binary64 and narrowing the result is not always
correctly rounded, even for normal inputs. Two 24-bit significands 12 binades
apart suffice. Each square fits exactly in binary64, but their sum can need
more than 53 bits.

## A family of failures, and the guard that catches it

The theorem [`widen_cr_f32_core`](../AsIf/Optimizations/HypotExact.lean)
requires bounds on the widened root and excludes the five binary64 words
centered on each binary32 midpoint. The
[decoded block](../AsIf/X86/HypotCRBlock.lean) specifies the result only in
lanes with a clear slow bit. The [array implementation](../kernels/x86_64/hypot.h)
uses separate intrinsics and scalar repair, which that proof does not cover.

| x bits | y bits | Exact RNE | Unguarded | Mask on 8 signed permutations |
|---|---|---|---|---|
| 4b100bfd | 454007fe | 4b100bfd | 4b100bfe | ff |
| 4b100c06 | 45400804 | 4b100c07 | 4b100c06 | ff |

For an integer b between −15 and 15, set m = 9440256 + 3b and
n = 12584960 + 2b. Use x = m, y = n / 4096. Then

```text
x² + y² − (m + ½)² = (8192 b + 4 b²) / 2²⁴.
```

The squared midpoint is exact in the binary64 binade [2⁴⁶,2⁴⁷).
The absolute difference is less than half its spacing, 2⁻⁷. Thus the
rounded sum is that squared midpoint, the binary64 root is m + ½
exactly, and narrowing always selects the even neighbor. The exact
sum lies strictly between m² and (m + 1)². Its position relative to
the squared midpoint is the sign of b. The correct result is m for
b ≤ 0 and m + 1 otherwise, including the exact tie at b = 0.
Even an exact sum followed by a rounded binary64 root and narrowing
would fail here. The displacement of the exact root from the midpoint
is less than 2⁻⁷ / (2m) < 2⁻³⁰, half the binary64 root spacing.

Scaling both inputs by 2ᵉ for −137 ≤ e ≤ 104 preserves normality of
both inputs, the hypot and the widened intermediates. With sign
choices and argument order this gives 60,016 distinct ordered pairs.
To predict the errors before running the test, note that m has the
parity of b. Rounding the widened tie fails for the eight negative
odd b and seven positive even b. There are 242 scales and eight signed
permutations per b. `make hypot-widen` checks the resulting counts
and the [repair mask](../tests/kernels/hypot_widen.c).
All 60,016 lanes are flagged, 29,040
provisional values are wrong and every final value is right. The inputs were
constructed, so this is not a fallback rate for real data.

Guarding widened results has precedents. The
[CORE-MATH hypotf implementation](https://gitlab.inria.fr/core-math/core-math/-/blob/df4d068f2408344133a0963b08b80ef6b0752fd2/src/binary32/hypot/hypotf.c)
by Alexei Sibidanov checks low bits and uses residuals for difficult
cases. That version addresses more rounding modes and distinguishes
signaling NaNs. [Borges](https://arxiv.org/abs/1904.09481) also studies
residual corrections for hypot.

## Narrowing at representable boundaries

[`HypotMidpoint.lean`](../AsIf/Optimizations/HypotMidpoint.lean) proves a
different criterion for the same binary32 result. Use nonnegative
magnitude codes. Write A and B for the two exact binary64 squares,
S = A + B for their real sum, s = RN64(S), r = RN64(√s). The proof
uses integer units of the respective least subnormals throughout.

* Every binary32 rounding midpoint m, including the one between the
  maximum finite value and the virtual finite successor 2¹²⁸, has
  at most 25 significant bits. Its binary64 encoding has the low
  28 bits clear. Its square has at most 50 significant bits and also
  fits in binary64. These are `midpoint` and
  [`midpoint_square`](../AsIf/Optimizations/HypotExact.lean).
* Rounding the sum and taking its rounded square root is a monotone
  map taking m² to m. Consequently it cannot take S from one side of
  a boundary to the other. If r is not a midpoint, RN32(r) already
  agrees with RN32(√S). This is `narrow_off_midpoints`. The five-word
  guard above is therefore sufficient but wider than necessary.
* If r is aligned, compute p = RN64(r²), H = max(A,B), L = min(A,B).
  Compare L with RN64(p − H). When r is a midpoint this determines
  the exact side of m². For p < H the difference is negative. For
  H ≤ p ≤ 2H subtraction is exact by Sterbenz. For p > 2H, p and
  H are multiples of H's grid spacing, so p − H is at least H's
  successor. Even a rounded difference exceeds L. The general lemma
  `residual_correct` works on arbitrary nonnegative finite grid points
  with no normality assumption.
* Move r by one binary64 word toward the indicated side, leaving
  equality alone. A different aligned word is at least 2²⁸ steps
  from m. It cannot cross or land on m with a one-step move. Narrow
  the result to nearest-even. This resembles the midpoint argument
  behind [rounding to odd](https://guillaume.melquiond.fr/doc/05-imacs17_1-article.pdf).
  It does not compute a fully correctly rounded odd binary64 norm.

`algorithm_correct` composes both rounded squares, rounded addition,
root, residual decision, adjustment and narrowing on every finite
pair. `result32_correct` lifts this to two arbitrary 32-bit words,
including either sign of zero. Infinity dominates all NaNs. Otherwise
NaNs yield 0x7fc00000. FP status flags, trapping and NaN payloads
are outside the statement. These theorems concern operations on integer
grids. They cover no compiler output or memory access.

## Native experiment

The [implementation](../kernels/hypot_midpoint.h) is separate from the
array routine above. It handles aligned words in the vector and uses scalar
code only for the final short tail.
It detects nonfinite results separately and restores the specified
NaN convention. Exact in-place output is supported for either input.
Other partial input/output overlaps are excluded.

[The independent generator](../tests/oracle/norms.py) represents input
magnitudes in least-subnormal units, adds their squares as unbounded
integers, and uses an integer square root to find the result spacing.
Comparing against the exact squared midpoint determines the low bit,
including a tie at a binade edge. The [driver](../tests/kernels/hypot_midpoint.c)
tests disjoint and in-place slices of lengths 1 to 128 and zero-length
calls. Its expected words do not use a rounded intermediate, a C norm
or the implementation's residual test.

On Zen 5 with Clang 23.1.5 and GCC 16.2.0, scalar and AVX-512, this
implementation and both older variants passed 1,140,324 input pairs.
NaNs from the older variants were compared by class. On an Apple M5 Pro with
Apple Clang 21.0.0 the scalar and NEON paths passed the same file.
Both builds used `-std=c11 -O3 -fno-fast-math -ffp-contract=off -fno-lto`
with `-march=x86-64-v4` or `-mcpu=native`. The same files also passed
at `-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all`
with `float-cast-overflow` added on Zen 5.
The original run left signed overflow unchecked. Nix's Clang passes `-fwrapv` and its GCC
`-fno-strict-overflow`, and both [hide it from UBSan](compiler-audit.md).
The complete stream has SHA-256
`f0ae6a3ae86cd1f8e6be6054038f1a48aae2dc2420a9979f8fc049f608dc354c`.
The numerical theorem covers all inputs. This run is a sample and has no
timing.

## Two wrong comparisons in Vulkan shaders

At `ddfffdfc` each row below was placed first in the inputs of
[the test](../tests/kernels/vulkan_hypot.c). The second row also set the test
radius to 8 and kept the shader's fixed guard of 2⁻²⁰. The integrated RDNA 2
GPU (Mesa 26.3.1 RADV) and llvmpipe (LLVM 21.1.8) returned the same wrong
answers.

| x, y and radius as binary32 words | Shader | Exact squared excess above the rounding midpoint squared | Wanted | Observed |
|---|---|---|---|---|
| `3f7fffef 3abffffd 3f800001` | `hypot_lt_f64` | 9 × 2⁻⁶⁶ | 0 | 1 |
| `40b504f3 40b504f3 41000000` | `hypot_lt_asif` with the original guard | 28570951 × 2⁻⁴⁴ | 0 | 1 |

In the first row the midpoint is 1 + 2⁻²⁴. Binary64 addition loses the
positive excess, so the root is exactly the midpoint and narrows to 1. The
guarded shader returned 0 for this row. The current test keeps the row and
[reports the mismatch](multi-arch.md#norm-comparison-on-rdna-2).

In the second row a negative residual just below −2⁻²⁰ passes the fixed
guard. A guard chosen for radius 1 does not carry over to other scales.

A proof that assumes a fused, correctly rounded operation needs a separate
check of the driver. The [Vulkan precision
rules](https://docs.vulkan.org/spec/latest/appendices/spirvenv.html)
give GLSL `Fma` the precision inherited from multiplication and addition.
