# Correct BF16 FMA with one nearest-even binary32 FMA

Given three BF16 input words, compute `a*b+c` with **one final rounding**
to BF16. The following implementation needs no directed rounding and no
native BF16 arithmetic. It works even if the product would underflow or
overflow binary32. Compute the product and sum in a *fused* operation.

```text
wide(x) = reinterpret_as_float32(uint32(x) << 16)
r = raw_uint32(fma_nearest_even(wide(a), wide(b), wide(c)))
m = r & 0x7fffffff
d = uint32(c & 0x7fff) << 16
far = d != 0 && d + 0x08000000 <= m
inc = far ? ((r >> 31) == (c >> 15)) : ((r >> 16) & 1)
return uint16(m > 0x7f800000 ? ((r >> 16) | 64)
                            : ((r + 32767 + inc) >> 16))
```

Use unsigned 32-bit operations including the comparison. The sum testing
`far` fits in 32 bits even at the largest addend. There is no test for a
tie: changing `inc` affects the high word only when the low word is
`0x8000`. Outside that case ordinary rounding and the corrected version
agree. The [previous algorithm](odd.md) needs two directed FMAs and
applies to binary16 as well.

[BFOne.lane_correct](../AsIf/Optimizations/BFOne/Bits.lean) proves this
sequence for **every triple of 16-bit words**. It uses nearest-even and
gradual underflow, with the same exponent range as binary32 and seven
stored fraction bits. It observes both zero signs, infinities and every
finite bit. Given any NaN encoding produced by the wide FMA, it quiets
the NaN and retains the sign and high payload, including when the low
payload would disappear. The arithmetic specification allows arbitrary
NaN encodings. Status flags, traps, alternate rounding modes and errno
are outside the contract.

## Why the addend suffices

Work in units of `2⁻²⁶⁶`, the square of the least BF16 subnormal.
Orient the product `P` and scaled addend `C` by the exact sum's sign,
so `P+C ≥ 0`. A narrow midpoint `M` has a binary32 code ending in
`0x8000`. In its neighborhood the binary32 step is `U` and the BF16
step is `65536 U`, even at the subnormal boundary. The highest midpoint
uses the virtual power of two above the largest finite value. Both ties
`M ± U/2` round to `M` in binary32.

Suppose `|P+C−M| ≤ U/2`. [BFOne.isolate](../AsIf/Optimizations/BFOne/Midpoint.lean)
proves a dichotomy:

* If `far` holds, `0 < |C| ≤ 255 U`. The midpoint is in the normal range.
  The product has an integer significand at most `255² = 65025`, so at
  this magnitude `P` is divisible by `256 U`. So is `M`. Their distance
  is at most `255.5 U`. Hence **`P = M`**. The addend sign relative to
  the sum determines which side of the tie is correct.
* Otherwise `C` is divisible by `U`. A BF16 addend is at least `32768 U`
  away from `M`, so `|P| ≥ 32767.5 U`. The same significand bound implies
  that `P` is divisible by `U`. Hence **`P+C = M`**. Keep ties to even.

`wide_cut` and `reduce_cut` compare the two computations at every BF16
boundary. [Float.lean](../AsIf/Optimizations/BFOne/Float.lean) restores
the sign, handles exact cancellation and exceptional inputs, and connects
both arithmetic grids to the [signed FMA specification](../AsIf/Float/Fused.lean).
[Bits.lean](../AsIf/Optimizations/BFOne/Bits.lean) proves the actual
shifts, masks, unsigned comparison, addition and truncation.

## How often does double rounding change the answer?

[Census.errors and Census.triples](../AsIf/Optimizations/BFOne/Census.lean)
prove **732,836,715,056 errors among 278,189,309,952,000 ordered finite
input triples** (about 0.26343% under uniform sampling of those words).
Both signed zeros count separately. This compares a correctly rounded
binary32 FMA followed by gradual BF16 narrowing with a correctly rounded
BF16 FMA. Extra flushing in a particular conversion instruction and
application input frequencies are separate questions.

The [signed error characterization](../AsIf/Optimizations/BFOne/Error.lean)
requires a product magnitude exactly on a midpoint, a nonzero addend of
magnitude at most `U/2`, and the unique addend sign that moves the exact
sum away from the even endpoint. A smaller sign-adjusted addend, including
one right at the binary32 tie, can thus defeat a seemingly generous amount
of intermediate precision.

The proof counts these triples without evaluating a function on every
one. [Index.lean](../AsIf/Optimizations/BFOne/Index.lean) factors each
nonzero BF16 magnitude on the `2⁻¹³³` grid uniquely as `u · 2^e`, with
`u` odd in `1..255` and `0 ≤ e ≤ A = 260 − floor(log₂ u)`. Write `v, B`
for the other factor and `w` for the sum of their exponents. For an error:

* `257 ≤ uv ≤ 511` and `149 ≤ w ≤ 385`.
* There are `min(w,A) − max(0,w−B) + 1` exponent splits, four pairs
  of multiplicand signs, and exactly one addend sign for each.
* The count of nonzero addend magnitudes is `2^(w−149)` for `w < 156`
  and `128(w−155)` otherwise.

[Count.lean](../AsIf/Optimizations/BFOne/Count.lean) proves the sum
using eight small correction totals checked by kernel reduction.
`Census.lean` proves the map from these parameters to error triples is
injective and onto. [HasSize](../AsIf/Semantics/Size.lean) means there
exists a duplicate-free list of the stated length with exactly the
specified members. It also proves uniqueness of that length.

## Cases that distinguish the algorithms

All values below are raw hex words. [Examples.lean](../AsIf/Optimizations/BFOne/Examples.lean)
checks the cases by kernel reduction.

| `a b c` | Binary32 FMA | Via binary32 | Corrected and exact | Case |
| --- | --- | --- | --- | --- |
| `7f60 3f92 8001` | `7f7f8000` | `7f80` | `7f7f` | False overflow |
| `0940 3f81 8001` | `09418000` | `0942` | `0941` | First eligible binade |
| `0003 4b01 8001` | `09418000` | `0942` | `0941` | Subnormal factor |
| `3f81 3fff 3880` | `40008000` | `4000` | `4000` | A 15-bin guard would fail |
| `3fc0 3f83 0000` | `3fc48000` | `3fc4` | `3fc4` | The zero check matters |
| `6f20 c1ca d864` | `f17c8000` | `f17c` | `f17d` | Negative product |
| `42e8 62d0 010a` | `663c8000` | `663c` | `663d` | Also fails via binary128 |
| `be40 ed3a 9edc` | `6c0b8000` | `6c0c` | `6c0b` | Opposite error via binary128 |

[NVIDIA/cccl #13262](https://github.com/NVIDIA/cccl/issues/13262) and
[the December 2026 host fix](https://github.com/NVIDIA/cccl/pull/13263)
document this problem and an alternative using a binary64 product, a
TwoSum residual, round-to-odd and direct narrowing. The last two cases
above come from the [regression test](https://github.com/NVIDIA/cccl/blob/022b6e812be89e83e203f41b3dcd1c1da0d0ffa4/libcudacxx/test/libcudacxx/std/numerics/c.math/fma_nvfp16_rounding.pass.cpp).
Its expected bits agree with the exact FMA. `BFOne.cccl` shows that
**ordinary nearest-even arithmetic in binary128 followed by nearest-even
BF16 conversion** gives different bits in both cases. A reference using
binary128 needs additional information about the exact side of a tie.
These examples do not establish how the original reference was implemented
or a defect in the merged TwoSum method. No CUDA execution was involved.

## Replay and independent check

```sh
make check replay
make bfone-census bfone-census-ubsan
```

On `z` (Ryzen 9 9950X, microcode `0xb404035`, Clang 23.1.5), the
[native census](../tests/llvm/bfone_census.c) loops over 1,065,369,600
ordered pairs of nonnegative finite BF16 encodings. It uses binary32
products, finds normal midpoints by their raw bits, computes the adjacent
step in binary64 and binary-searches actual BF16 addends. Subnormal
products cannot hide even the smallest nonzero addend. The scan uses
sign symmetry and the error characterization; it independently checks
the count without the odd factorization. It found 52,600,624 qualifying
signed product pairs and the same number of errors as Lean, including
30,146,560 at the overflow midpoint and 4,840,998,856 with a subnormal
factor. The latter breakdown is from the scan.

For each qualifying magnitude pair, the scanner also probes eight
signed cases, including zero, the last hidden addend and the next word.
Of 105,201,248 probes (including repeats), 65,750,780 changed on
double rounding. All corrected results matched a separate [576-bit
integer oracle](../tests/llvm/odd_oracle.h). The optimized and UBSan
builds agreed. These probes are a targeted hardware check. The exhaustive
triple result comes from the proof.

Flags: `-std=c2x -O3 -march=native -fno-math-errno -fno-fast-math
-ffp-contract=off -fno-lto -fPIC`, `-O2 -fsanitize=undefined
-fsanitize-trap=all` for the alternate build. The [build](../experiments/odd/targets.mk)
also checks the disassemblies for scalar hardware FMA.

```text
2d14368ea150588b06ac63ce6c1aebd459c6f707d7c2cffbde26de89b8cdf660  tests/llvm/bfone_census.c
9f23b78d1773fa94e63057d1c813afd623f3a68609715635ba4dc1571d2f3016  build/bfone-census
30a956f120cfc424f3a43b0c089d1c42565232efd9e62635054d522a56010c1a  build/bfone-census-ubsan
```
