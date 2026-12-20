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
