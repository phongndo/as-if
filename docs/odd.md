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
For BF16 alone, [the midpoint characterization](bfone.md) also gives
an exact algorithm with one ordinary FMA and a count of double-rounding
errors over all finite triples. [One finite example](bfone.md#how-much-precision-suffices)
fails at every intermediate precision from 10 through 260 bits.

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

## LLVM and x86 checks

The opt-in [as-if-odd pass](../llvm/Odd.h) runs **after vectorization**.
It requires x86-64 and explicit `+avx512f,+fma`, plus `+f16c` for
half or `+avx512bf16,+avx512bw,+avx512vl` for BF16. It skips targets
advertising native AVX-512 FP16 for the half case. The experiment
assumes the ordinary LLVM FP environment, including gradual underflow
and nearest rounding in MXCSR. For example:

```sh
make plugin build/odd-stock.ll
opt -load-pass-plugin=build/AsIf.so -passes=as-if-odd -verify-each \
    -S build/odd-stock.ll -o build/odd-opt.ll
make check replay odd-shapes odd-native odd-isa bfloat-pack
```

The advertised instruction set alone cannot establish that lowering
will succeed. `make llvm-lowering` checks the [target and refusal
cases](../tests/llvm/lowering.py).

* The [hardware guard](../llvm/HardwareFP.h) declines `noimplicitfloat`,
  the `use-soft-float` attribute and `+soft-float` even if the target
  advertises AVX-512F and FMA. [Software floating point](compiler-audit.md#software-floating-point-target-selection)
  can leave the inserted operations without a legal lowering.
* The pass raises `min-legal-vector-width` to 512 on each function it
  changes. Without this, `llc` [aborted](compiler-audit.md#512-bit-vectors-that-the-target-splits)
  on targets tuned for 256-bit vectors. The performance cost there is
  unmeasured.
* The pass declines a one-lane `<1 x bfloat>` FMA when an operand would need
  a freeze, as a plain load does. LLVM without the pass still flushes
  subnormals there, so the result stays wrong. See the
  [reproducer](compiler-audit.md#bf16-loads-that-llvm-flushes).

The pass handles ordinary `llvm.fma` on scalar values or fixed vectors
of 1–16, 32 or 64 elements. It freezes potentially undefined operands
before either FMA, zero-pads short vectors and splits wide ones. It
skips fast-math flags, non-IEEE denormal modes, strict functions and
calls, operand bundles, must-tail calls and accuracy metadata.
The [translation test](../tests/llvm/odd.py) follows every output
lane back through the actual shuffles and arithmetic of 75 functions
with and without `noundef`. There are 931 lanes, reducing to two
distinct Lean terms after renaming and sharing identical expressions.
The kernel checks each by definitional equality and the lane theorems.
Corrupting the rounding direction or the correction gives a checked
counterexample; crossing input lanes in either format is rejected.
The reader also tests 17 refusals. This checks the reflected **defined**
lanes. The parser, lane mapping, broader LLVM refinement (including
poison and NaN payload rules) and backend remain separate obligations.

On the Ryzen 9 9950X (microcode `0xb404035`), Clang/LLVM 23.1.5:

* `odd-shapes` compiled all 75 functions with independent memory-ABI
  wrappers. All 953,344 lane observations passed.
* `odd-native` compiles [two C loops](../experiments/odd/rows.c) with
  `-O3 -fno-fast-math -ffp-contract=off -fno-lto -march=native
  -fno-math-errno -fPIC`, `opt -passes='default<O3>'`, then optionally
  `as-if-odd`, then `llc -O3 -relocation-model=pic`. The [driver](../tests/llvm/odd.c)
  checked 8,289,540 triples per format against [signed magnitude
  arithmetic with 576-bit integers](../tests/llvm/odd_oracle.h).
  It exercises lengths 0–129, a 40³ edge grid, every 16-bit word in
  each position with selected partners, cancellation and 2²² generated
  triples. NaNs must be quiet with preferred or input payload. Both
  transformed rows passed. Stock half passed; stock BF16 differed on
  616,755 cases. A binary32 FMA with gradual narrowing differed on
  53,930 and the flushing conversion changed another 562,825 answers.
  The suite intentionally stresses these cases. These counts do not
  estimate their prevalence in an application.
* `odd-isa` independently observes the three widened operands and both
  directed FMAs in 16 hardware lanes. [Lean](../tests/isa/Odd.lean)
  matched those, the final compiled row and the integer oracle on
  16,384 triples, ignoring NaN sign and payload. See Intel SDM
  325383-093US, vol. 2C, pp. 5-220ff (infinite-precision multiply-add
  before rounding) and 5-68ff (half narrowing). The compiled half row
  uses `vcvtps2ph $4` with MXCSR rounding. ELF function sizes changed
  from 3,280 to 497 bytes for half and 2,767 to 761 bytes for BF16.
  The transformed object has no undefined symbols. The stock half row
  calls `__truncdfhf2` after scalar binary64 FMAs.

`make bench-odd` runs the [additional controls](../benchmarks/odd-plan.md)
on the same triples and checks both row boundaries with inaccessible
pages at lengths 0–257. It verifies both link orders and all the planned
benchmark inputs against the integer oracle.

## Row performance

On this CPU without AVX-512 FP16, replacing the stock half lowering
with `as-if-odd` sped up 4,096 warm FMAs by **106–107×**. The baseline
is unusually expensive: LLVM emits scalar binary64 operations and calls
`__truncdfhf2`. A hand-written vector implementation of the same two
directed FMAs beat the pass. The latter comparison is a better guide to
the remaining machine-code work.

[Plan](../benchmarks/odd-plan.md) and [replay](../benchmarks/README.md#first-cpu-study),
revision `7e8bcbff6d511a3b3872ec98dbdbb2da2292bf7c`. Each range spans
three seeds and two layouts. Times are ns/element for the [warm
arrays](../benchmarks/evidence/odd-hot.tar.gz). `pair` uses two directed
FMAs with masked tails. `screen` retries a vector on possible midpoints.
`integer` uses integer rounding after the pair. `single` and stock BF16
agree on these inputs but fail on other inputs in the test suite.

| Format | Baseline | Baseline time | Pass time | Baseline / pass |
|---|---|---:|---:|---:|
| half | stock | 5.557–5.599 | 0.0521–0.0524 | **106.01–107.29** |
| half | pair | 0.0433–0.0437 | 0.0534–0.0536 | **0.812–0.823** |
| half | screen | 0.0572–0.0579 | 0.0532–0.0535 | 1.076–1.091 |
| half | single, approximate | 0.0341–0.0343 | 0.0531–0.0535 | 0.641–0.647 |
| BF16 | stock, approximate | 0.7120–0.7131 | 0.0723–0.0728 | 9.805–9.851 |
| BF16 | pair | 0.0637–0.0639 | 0.0737–0.0741 | **0.860–0.865** |
| BF16 | screen | 0.0722–0.0739 | 0.0737–0.0741 | 0.979–0.998 |
| BF16 | integer | 0.0664–0.0671 | 0.0736–0.0741 | 0.901–0.905 |
| BF16 | single, approximate | 0.0489–0.0499 | 0.0737–0.0741 | 0.660–0.676 |

First layout, seed 11, half: stock / pass 106.011× [105.785, 106.170],
pair / pass 0.823× [0.811, 0.828]. The half vector loop in
`build/odd-opt.o.dis` loads 32 lanes, extracts three upper halves and
reassembles a full vector for the store. Its scalar tail moves a low
bit through integer and mask registers. The hand-written `pair` works
in groups of 16 and uses a masked final vector.

| Control input | Half stock / pass | Half pair / pass | BF16 pair / pass |
|---|---:|---:|---:|
| [Mixed](../benchmarks/evidence/odd-mixed.tar.gz) | 106.15–107.08 | 0.805–0.817 | 0.863–0.875 |
| [Tiny](../benchmarks/evidence/odd-tiny.tar.gz) | 685.11–703.01 | 0.806–0.819 | 0.869–0.872 |
| [3 elements, offset](../benchmarks/evidence/odd-size.tar.gz) | 1.75–1.79 | 0.114–0.115 | 0.536–0.537 |
| 17, offset | 22.94–23.47 | 0.549–0.563 | 0.605–0.609 |
| 257, offset | 101.44–101.81 | 0.845–0.851 | 0.888–0.890 |
| 65,539, offset | 83.94–85.91 | 0.825–0.833 | 0.842–0.844 |
| [16,777,216 elements](../benchmarks/evidence/odd-stream.tar.gz) | 31.14–31.88 | 0.951–0.958 | 1.003–1.007 |

For tiny inputs the stock half path took 35.75–36.75 ns/element.
The artificial distribution stresses underflow. At length three even
the stock BF16 code was faster (0.651–0.656× stock / pass). Full
tables for all 396 comparisons, with times and intervals, are retained.
The [compiler measurement](../benchmarks/README.md#compiler-costs) gave
about 28 µs per copy of the two-loop module in the pass itself.
The pass loses to the hand-written pair in every row above except the BF16
stream, where they are level. These results concern the
specified loops and host. They do not measure a native half FMA, a
contraction of two separate rounded operations, or an application.

## A failure after correct IR

Packing narrow BF16 values into a vector can flush them. A scalar tail that
inserted narrow operands into vectors returned zero for
`fma(0001,3f80,0000)`. The pass therefore widens scalars first. Running
`default<O3>` **after** the pass brings the problem back: SLP packs the other
two operands, and `fma(3f80,0001,0000)` at index two of a length-three row
fails. A test with the subnormal only in operand one misses this. The late
pipeline above and a check for unexpected XMM BF16 conversions cover the
frozen loops.

`make bfloat-pack` reproduces a smaller [load/insert/freeze/store
example](../tests/llvm/bfloat-pack.ll) without any arithmetic. `llc
-O3 -mcpu=native` emitted two `vcvtneps2bf16` instructions. For
each of two lanes over all 65,536 words, 254 subnormals flushed and
126 signaling NaNs were quieted. With `-mattr=-avx512bf16` the two
`__truncsfbf2` calls still quieted those NaNs. The plain BF16 variant
without `freeze` and the frozen integer variant both copied every bit
in both builds. The [LLVM 23 freeze semantics](https://github.com/llvm/llvm-project/blob/llvmorg-23.1.5/llvm/docs/LangRef.md#L13453-L13468)
preserve defined input elements; [NaN representation bits](https://github.com/llvm/llvm-project/blob/llvmorg-23.1.5/llvm/docs/LangRef.md#L4230-L4253)
are preserved without floating-point math. The workaround is local to
the tested pipeline. It gives no guarantee for arbitrary surrounding IR.

SHA-256 for the pinned checks:

```
6844bbf3e5c1833979df3688ed08a81575b8e931b0dbe62e9366e64ca7add99d  odd-input.ll
6f41b8d1ca387f107eb3387e1aacf26ead99774c4db05dddc74f532abdbf6d66  odd-stock.ll
945e939e68777009029f5ab7b561661922d3200af11bcb2ee3307eb3110cca6d  odd-opt.ll
49f3b54ae4c94bd2f94240eb50f9a42eb0815b77d6f45607e4fa2f1b453fbdf9  odd-stock.o
e2dbc4f820ff68f3abacd8f696076bde51e00958e5801bee0a667013213c8d0a  odd-opt.o
5be6f6aa287cf11ec605ff02594c0b7b00a7f6bae1e4e9526184c37aa5efec29  odd-fixture.after.ll
ebfc5a2117503cde9c41fcfc36bada3ff05a6efaa694e7da30830488f937a9fa  CheckOdd.lean
f2f9e5820d64c680be6f51458e1b318be7a2211b2937543db20c85c3686a5ae1  bfloat-pack.o
47684db384c14bd9ac93900fa738cfd7cfe522dd50bca9ad4a59eab4e24bee39  bfloat-pack-soft.o
```

## Prior work

Round to odd and the double-rounding result are established. See
Boldo and Melquiond, [*When double rounding is odd*](https://guillaume.melquiond.fr/doc/05-imacs17_1-article.pdf),
Algorithm 1, and [*Emulation of a FMA and Correctly Rounded Sums*](https://doi.org/10.1109/TC.2007.70819),
[§III, Theorem 3](https://guillaume.melquiond.fr/doc/08-tc.pdf), including
their Coq verification. Their result on real numbers leaves overflow
to the implementation. The directed pair with the same zero-sign
choice was proposed for **scalar RISC-V half** in
[LLVM #242901](https://github.com/llvm/llvm-project/pull/242901)
(closed without merge). Here it is used for x86 vector lanes and accounts for
the BF16 converter's treatment of subnormals. What this page adds is the
proof that includes overflow, signed zeros and special values for both
formats, and the x86 pass.

LLVM [#98389](https://github.com/llvm/llvm-project/issues/98389) and
[#171904](https://github.com/llvm/llvm-project/pull/171904) explain the
half promotion to binary64. The cheaper binary32 promotion for
[approximate vector FMA](https://github.com/llvm/llvm-project/pull/235208)
requires `afn`. Related RISC-V proposals
[#244056](https://github.com/llvm/llvm-project/pull/244056) and
[#245998](https://github.com/llvm/llvm-project/pull/245998) address
exact vector half FMA with and without vector binary64.
