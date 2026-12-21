# Reciprocal square root and the cost of an intermediate rounding

[Run the checks](running.md#accelerator-records) · [CUDA integer predicates](accelerators.md#replacement-root-checks)

## What changes when square root is rounded first

Let RN mean binary32 nearest-even with gradual underflow. For positive
finite x, compare the direct answer `RN(1/√x)` with the staged expression
`RN(1/RN(√x))`. The difference arises from rounding the operand of a
second operation. This is distinct from converting the same real answer
through binary64.

**Independently reproduced.** Two integer enumerations and an all-input
execution on a Tesla T4 give the same total. In the table, direction
means staged relative to direct.

| Inputs | Lower by one | Same | Higher by one |
|---|---:|---:|---:|
| [1,2) | 1,452,933 | 5,481,553 | 1,454,122 |
| [2,4) | 726,905 | 6,932,871 | 728,832 |
| Positive subnormals | 969,762 | 6,449,743 | 969,102 |
| All positive finite | 277,809,188 | 1,583,081,591 | 278,204,260 |

The first two rows recur 127 times each among normal numbers.
There are 556,013,448 mismatches. For example, at `3f800001` the
square root rounds to 1, so the staged answer is 1. The direct
answer is `3f7fffff`. At `00000003` the staged answer `645105eb`
is one below `645105ec`. The selected IEEE extensions agree on ±0,
infinities and negative inputs if quiet NaNs are compared by class.
Flags and payloads are outside this comparison.

## Why the discrepancy is at most one step

Here is an arithmetic argument. Set N = 2²³ and write
`x = 4^k t/N` with N ≤ t < 4N. Put `z = √(t/N)` and q equal to
the nearest integer to Nz. After removing the power of two, the
rounded square root is q/N. Scaling introduces no further rounding
because all square roots and their reciprocals stay well within the
normal exponent range even for the extreme inputs. Nearest rounding
commutes with these exponent shifts, including at powers of two.

Both unrounded reciprocals are in [1/2,1], with grid spacing 1/(2N).
Their separation is `|z − q/N| / (z q/N) < 1/(2N)`. The numerator
is at most half a root step, and the denominator exceeds 1 unless
z = 1, where the numerator is zero. Two numbers this close cannot
round two steps apart. The argument works at other binary precisions
whenever the exponent bounds and normalization hold.

## Counting by input and by output

[The census](../tests/cross/split_root.c) first rounds √(Nt), then
rounds `2N²/q` to an integer. The direct calculation instead rounds
`√(4N³/t)`. Both outputs use units of 1/(2N). Integer Newton iteration
finds the lower endpoint, and an exact squared comparison selects
the nearest integer. This pass handles subnormal words individually.

A second enumeration avoids square roots altogether. Cross an output
boundary n + 1/2, for N ≤ n < 2N. Put `h = 2n + 1` and `B = floor(4N²/h)`.
The staged output exceeds n precisely when q ≤ B, and the direct
output exceeds n precisely when `t h² < 16N³`. Thus the largest
integer inputs on the two sides of the decision are

* `r = floor((2B+1)² / (4N))` for the staged test
* `c = floor(16N³ / h²)` for the direct test.

There is no tie. An odd square cannot be divisible by 4 and h is an
odd integer greater than 1 that cannot divide a power of two. The
two real cuts differ by less than 2 because B + 1/2 and 4N²/h are
both below 2N and less than 1/2 apart. Only integers strictly above
the smaller floor and at most the larger floor contribute. Each
mismatching word crosses one boundary by the preceding bound.

Skip odd t ≥ 2N, since no such significand occurs in the upper
binade. For each remaining t the multiplicity is 127 plus the number
of positive j for which `4^j` divides t. Indeed a subnormal in
units of 2⁻¹⁴⁹ must equal `t / 4^j` for some j ≥ 1, and every
such integer lies in [1,N). The two counts agree separately by sign.

## Which implementations were checked

The [physical T4 record](accelerators.md#physical-t4-pilot) tests the
CUDA code as compiled. [The scalar ledger](../tests/oracle/evidence/full/index.tsv)
covers a separate implementation. Neither establishes an all-word
claim for the AVX-512 or Metal kernel. At `75a79f76` the AVX-512
test traversed [1,4) and used a scalar path for its extra examples.
The Metal grid also covered [1,4). The original performance figures
and test descriptions remain available at that revision. They are
outside the present correctness comparison.

[RsqrtCR.lean](../AsIf/Optimizations/RsqrtCR.lean) contains a
natural-number scaling identity, conditional algebraic identities
for error terms, and the concrete root/division counterexample at
`3f800001`. It does not prove that device normalization preserves all
inputs, that rounded residual sums are exact, or that a compiled
program implements the algorithm. The old inference from a power
identity to executable all-word correctness is **overstated**.
