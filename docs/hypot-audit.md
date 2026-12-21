# When widening a two-dimensional norm loses the last bit

[Review](review.md) · [Distance study](hypot.md) · [Reproducer](../tests/kernels/hypot_widen.c)

## CLM-009 and the guard on the widened square root

**Refuted** at `75a79f76` for the statement in section 2 of the
distance study that widening alone works throughout the normal range.
Two 24-bit significands separated by 12 binades suffice. Each square
fits exactly in binary64. Their sum can require more than 53 bits.

**Reproduced under its stated assumptions** for the guarded algorithm
on the following family. The actual
[theorem](../AsIf/Optimizations/HypotExact.lean) `widen_cr_f32_core`
requires bounds on the widened root and exclusion of the five binary64
words centered on each binary32 midpoint. The
[decoded block](../AsIf/X86/HypotCRBlock.lean) specifies the result
only in lanes with a clear slow bit. The [array implementation](../kernels/x86_64/hypot.h)
uses separate intrinsics and scalar repair. The proof about the decoded
block does not cover that implementation.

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
On z all 60,016 lanes were flagged, 29,040 provisional values were
wrong and every final value was right. This constructed fraction has
no interpretation as a production fallback rate.

Run `make hypot-widen` on the audited revision. For the inherited
revision copy only the C test into place, then run on x86-64-v4 Linux

```sh
mkdir -p build
clang -std=c11 -Wall -Wextra -Werror -O3 -fno-fast-math -ffp-contract=off \
  -fno-lto -march=x86-64-v4 tests/kernels/hypot_widen.c \
  kernels/x86_64/hypot_cr.S -lm -o build/hypot-widen
build/hypot-widen
```

Guarding widened results has precedents. The
[CORE-MATH hypotf implementation](https://gitlab.inria.fr/core-math/core-math/-/blob/df4d068f2408344133a0963b08b80ef6b0752fd2/src/binary32/hypot/hypotf.c)
by Alexei Sibidanov checks low bits and uses residuals for difficult
cases. That version addresses more rounding modes and distinguishes
signaling NaNs. [Borges](https://arxiv.org/abs/1904.09481) also studies
residual corrections for hypot. This family is an independently
constructed counterexample to the repository text. Priority is open.

## Narrowing at representable boundaries

The [new proof](../AsIf/Optimizations/HypotMidpoint.lean) gives a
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
  agrees with RN32(√S). This is `narrow_off_midpoints`. In particular
  the five-word guard in the older theorem is sufficient but wider
  than necessary.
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
are outside the observation. These are integer-grid operation proofs.
They do not verify a C compiler, memory accesses or a new binary.

## Native experiment

The [implementation](../kernels/hypot_midpoint.h) is separate from
the inherited array routine. It processes aligned words in the vector,
with no per-lane scalar fallback other than the final short array tail.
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

On z with Clang 23.1.5 and GCC 16.2.0, scalar and AVX-512, the new
implementation and both legacy variants passed 1,140,324 input pairs.
Legacy NaNs were compared by class. On a, Apple M5 Pro with Apple
Clang 21.0.0, the new scalar and NEON paths passed the identical file.
Both builds used `-std=c11 -O3 -fno-fast-math -ffp-contract=off -fno-lto`
with `-march=x86-64-v4` or `-mcpu=native`. The same files also passed
at `-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all`
with `float-cast-overflow` added on z. The complete stream has SHA-256
`f0ae6a3ae86cd1f8e6be6054038f1a48aae2dc2420a9979f8fc049f608dc354c`.
This is sampled machine evidence even though the numerical theorem is
universal. No timing inference follows from it.

## Vulkan controls for CLM-009

At `ddfffdfc` on z I inserted each row below first in `specials` in
[the host](../tests/kernels/vulkan_hypot.c) and printed `hout[0]` before
the old `exact shader` assertion. For the second run only, set the
first test radius to 8, preserving the launcher's absolute `2^-20`
guard. I compiled with Clang 23.1.5 using the root `FLAGS` and
`-lvulkan -lm`. I ran the same `spirv-as --target-env vulkan1.1` images
on physical AMD RAPHAEL_MENDOCINO (1002:13c0, Mesa 26.3.1 RADV)
and llvmpipe (LLVM 21.1.8, 256 bits, one worker). Both returned
the same incorrect strict comparisons below.

| x, y and radius as binary32 words | Shader | Exact squared excess above the rounding midpoint squared | Wanted | Observed |
|---|---|---|---|---|
| `3f7fffef 3abffffd 3f800001` | `hypot_lt_f64` | 9 × 2⁻⁶⁶ | 0 | 1 |
| `40b504f3 40b504f3 41000000` | `hypot_lt_asif` with the original guard | 28570951 × 2⁻⁴⁴ | 0 | 1 |

The first radius is already in the experiment. The midpoint is
1 + 2⁻²⁴. Even ideal RN64 addition loses the positive excess.
Taking the root returns the exact midpoint, which rounds to 1 on
narrowing. The guarded subtraction path returned 0 on both devices.
The second radius was in the shader comment's claimed range but
outside the host's actual test set. The fixed guard lets a negative
residual just below −2⁻²⁰ through. This refutes extrapolating that
guard across scales. It does not invalidate the old samples at 1.

SHA-256 of the unmodified binaries was
`5e44aa0a2a77578fc6fed5d016fc6da2898660c4284bb0a4eb1eccf115dd0dcb`
for the sqrt comparison and
`ea414b9b1b6693b23ace1ed4505d8c3eaa5518422c4f3dbca3bceb2f4761bdc3`
for the guarded comparison. A numerical argument that assumes fused
RN operations needs a separate backend check. The [Vulkan precision
rules](https://docs.vulkan.org/spec/latest/appendices/spirvenv.html)
give GLSL `Fma` the precision inherited from multiplication and addition.
