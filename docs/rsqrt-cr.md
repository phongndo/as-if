# Reciprocal square root and the cost of an intermediate rounding

[Run the checks](running.md#accelerator-records) · [CUDA integer predicates](accelerators.md#replacement-root-checks)

## What changes when square root is rounded first

Let RN mean binary32 nearest-even with gradual underflow. For positive
finite x, compare the direct answer `RN(1/√x)` with the staged expression
`RN(1/RN(√x))`. The difference arises from rounding the operand of a
second operation. This is distinct from converting the same real answer
through binary64.

[Two integer enumerations](../tests/cross/split_root.c) and an
[all-input run on a Tesla T4](accelerators.md#physical-t4-pilot) give the same
total. A separate [integer recount](../tests/oracle/direct_count.cpp)
uses two normal binades weighted by 127 and counts positive subnormals
individually. Run `make direct-oracle` for that reduction. Use
`make evidence-math` for the [per-binade device counts](../benchmarks/evidence/direct/asif-direct-check.00).
The table gives the staged answer relative to the direct one.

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

The first enumeration rounds √(Nt), then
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

| Implementation | Evidence |
|---|---|
| CUDA | [All 2³² words on a T4](accelerators.md#physical-t4-pilot), as compiled there |
| Scalar `rsqrtf` in the math core | [All-input ledger](../tests/oracle/evidence/full/index.tsv) for separate code |
| Scalar and AVX-512 from `rsqrt_cr.h` | [All words, scalar and every lane position](../tests/oracle/evidence/rsqrt-lanes.json) on one Ryzen 9 9950X |
| Metal | [1, 4) only |

The [CORE-MATH log](../tests/oracle/evidence/core-math.txt) records
`rsqrtf` for the [math-core function](../kernels/x86_64/math_core_cr.h)
`as_if_rsqrtf_cr`. The [other scalar implementation](../kernels/x86_64/rsqrt_cr.h)
`as_if_rsqrtf_cr_scalar` and its AVX-512 counterpart use the integer
midpoint test below. Neither inherits that CORE-MATH comparison. The
[timed direct inverse roots](direct-root.md) are a separate experiment.

[RsqrtCR.lean](../AsIf/Optimizations/RsqrtCR.lean) contains a
natural-number scaling identity, conditional algebraic identities
for error terms, and the concrete root/division counterexample at
`3f800001`. It does not prove that device normalization preserves all
inputs, that rounded residual sums are exact, or that a compiled
program implements the algorithm.

## Exponent restoration outside the reduced interval

A test on [1, 4) cannot see how the exponent is restored. At `75a79f76`,
changing `_mm512_slli_epi32(k, 23)` to a shift by 22 in
[the vector implementation](../kernels/x86_64/rsqrt_cr.h) left the test
passing, although a vector of 4.0 then returns `3f400000` (0.75) instead of
`3f000000` (0.5). The shift does nothing on [1, 4), and the extra cases took
a fallback or a scalar tail. The original shift was correct.

The [current test](../tests/kernels/rsqrt_cr.c) checks both midpoints of
the reported positive normal answer y using the input bits directly.
For adjacent midpoint m, the sign of x·m² − 1 locates the exact result
relative to m. The integer significands need at most 24 + 2·25 bits
in the product. At a binade boundary the lower spacing can be half the
upper one. Each midpoint has an odd part greater than one, so no positive
dyadic x gives a tie. Special cases require the specified zero or infinity
sign or a quiet NaN of either sign. Payload and exception flags are
outside this test. An invalid finite fill catches unwritten outputs.

The ordinary run adds an all-normal 16-lane row for every normal
exponent and explicit mixed-vector and tail cases. It catches the
mutation at `00800000`. The original all-word run at `882c9584`
placed each word in just one lane. Its transcript is unavailable.

### Which lane saw which word?

For a word ordinal $i$ in $[0,2^{32})$, let $j$ be its low four bits,
the position within a vector. Phase $p$ from 0 through 15 supplies

$$
x=i\mathbin{\mathrm{xor}}p\mathbin{\mathrm{xor}}(p\ll(4+j)).
$$

The low four bits of $x$ recover $j$ by XOR with $p$. With $j$ known,
the same two XOR operations recover $i$. The [checker](../tests/kernels/rsqrt_cr.c)
does this at the comparison site, checking both the ordinal and the lane
before counting the result. At fixed $p$ each word occurs once. At fixed
$x$ every lane occurs once across phases. The high mask changes only
fraction bits. A positive normal always has positive normal neighbors,
so a whole-vector fallback for exceptional inputs cannot hide its
vector result. The ordinary mixed cases still have a separate role.

The [record](../tests/oracle/evidence/rsqrt-lanes.json) at `ed95aca3`
covers 4,294,967,296 scalar and 68,719,476,736 vector comparisons on a
Ryzen 9 9950X with Clang 23.1.5. All passed. The [recorder](../tests/oracle/rsqrt_record.py)
first requires the shift mutant to fail and the layout checker to
reject omission of the low XOR. It also rejects a seventeenth phase
and a scalar build offered as a vector check. Each executable has a
recorded hash and count of vector estimate instructions in its
disassembly. This leaves arbitrary lane mixtures, other processors
and the correspondence between source and instructions open.

## An inexact split that still gets the sign right

The algorithm splits the midpoint square as `m² = t_hi + t_lo`. That sum is
not always exact. Take the adjacent input words
`407fe001` and `407fe002`. In the scalar path both choose
`3f000800` as the lower endpoint. Thus m = 16781313 · 2⁻²⁵ with
m² = 281612466003969 · 2⁻⁵⁰. The two stored words `3e801001` and
`32801000` sum to **one unit of 2⁻⁵⁰ less**. The last addition
of h² is halfway between binary32 values at the scale of the low
component and rounds down to even. The final words `3f000801` and
`3f000800` are nevertheless both correct.

This refutes an intermediate property. The Lean splitting identity
remains true. Its low part is an unevaluated sum of exact integers.
Storing that sum in a single binary32 register is another rounding.
In a [replay of the scalar equations](../tests/oracle/rsqrt_split.c)
(`make rsqrt-split`) over all
8,388,608 adjacent midpoints on [½, 1], 3,190,221 stored squares were
one unit low and the rest were exact. For each midpoint the rounded
residual sign still selected the correct side on the two binary32
inputs bracketing 1/m². This test does not enumerate distant inputs
or establish that the intermediate root estimate selects that bracket.

## Scope of the exponent and reference proofs

[RootReduction](../AsIf/Optimizations/RootReduction.lean) defines the
direct word by locating the exact product on the ordered binary32 grid.
For every positive finite input `valid_iff` equates the compact integer
predicate with equality to that word, even for a proposed answer in
the wrong binade. It includes the asymmetry around powers of two and
guards on the width of shifts. `lift_exact` covers the binary32
multiplication of subnormals by 2²⁴. `direct_reduce` proves a word
identity for the reference on the full positive finite domain.

For an arbitrary core, `from_reduced_test` requires both strict midpoint
tests to hold on the reduced domain. For positive normal words the
bit-vector theorems `lane_transport` and `fast_transport` cover two
ways to implement the exponent adjustment. In the latter, extract
`b = (u - 0x3f800000) & 0xff000000`, use `u - b` as the reduced word,
then subtract the arithmetic right shift of b by one from the returned
word. These theorems allow testing a fixed scalar map on just [1,4)
**if** the normalization, core and restoration implement those maps.
They leave that connection to emitted instructions and lane selection
open. The executable checks include these parts independently.

## Generated CUDA copy

The scalar [header](../kernels/x86_64/rsqrt_cr.h) is embedded in the CUDA
source by the [science generator](../tools/gen_cuda_math_sci.py).
[A test](../tests/cross/science_source.py) requires the generated copy to
match byte for byte, and checks that it rejects a changed output or header.
