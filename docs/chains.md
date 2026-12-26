# Pulling comparisons through rounded operations

Consider a comparison of an expression in one input with a constant.
The only observable is the Boolean. In the expression, a step may:

* add or subtract a finite constant of either sign;
* multiply or divide by a positive, finite constant;
* evaluate `fma(x, a, b)` with finite `a > 0` and finite `b`;
* take a square root.

All operands have one binary format. Each instruction rounds separately
to nearest, ties to even, with gradual underflow. FMA rounds only once.
Traps, FP status flags and errno are excluded. The input, intermediate
results and final comparison constant may be zeros of either sign,
finite values, infinities or NaNs. All 16 LLVM comparison predicate
masks are covered.

Computing exact preimages of rounded monotone operations is
[established](#prior-work). This page adds a Lean proof for chains of these
steps on all words, and an experimental compiler use. The composition
proof accepts any finite list with valid cut certificates. The 32-step
limit belongs to the [LLVM matcher](../llvm/AsIf.cpp).

## Why three boundaries suffice

Number the **ordered** inputs from 1 (−∞) through `2·inf+1` (+∞), where
`inf` is the positive infinity encoding. Both zeros get key `inf+1`.
Give all NaNs key 0. A rounded positive-slope affine operation preserves
infinities and propagates NaNs. A square root maps all strictly negative
inputs to NaN. With this convention every step is nondecreasing in key.
The comparison still treats every NaN as unordered.

For a non-NaN comparison constant with key `y`, take the preimages of
the closed prefixes ending at **0**, **y−1** and **y**. Their last keys
partition the inputs into unordered, less, equal and greater. Some parts
can be empty. The first boundary is important even when the threshold is
positive: a square root can see a negative input rounded to −0 by an
earlier operation. For example, in binary32 with `u = 2⁻¹⁴⁹`,
`sqrt(x/320) ≤ 0` accepts the entire closed interval `[−160u, 160u]`.
At each endpoint the division tie rounds to zero. The next more negative
input produces a NaN at the square root. A guard on `x ≥ 0` would lose
160 inputs.

## Evidence

1. [Ordered](../AsIf/Float/Ordered.lean) relates the key representation
   to the signed exact arithmetic model. `rounded_mono` proves monotonicity
   using the [nearest-even rational proof](../AsIf/Float/Round.lean).
   `roundedLe_iff` reduces a test against a key to one midpoint comparison.
   Negative edges use the reflected magnitude pair with its own tie parity.
2. [Chain](../AsIf/Optimizations/Chain.lean) proves monotonicity of both
   kinds of steps. It checks an edge by testing the last accepted input
   and, unless at +∞, the next input. The square-root test uses the
   [adjacent-product theorem](root.md). `edge_iff` proves necessity and
   sufficiency; `path_sound` composes the checks. `propose_ok` proves that
   a terminating binary search always supplies a valid path.
3. [ChainOps](../AsIf/Optimizations/ChainOps.lean) gives a separate
   execution on interchange words. Finite values are signed integers in
   units of the smallest subnormal. Division uses the exact divisor, and
   the FMA definition is the same one used for dynamic root comparisons.
   `run_correct` proves the key calculation agrees after every chain,
   for every input word and every sequence of NaN results.
4. [Chain.sound](../AsIf/Optimizations/ChainCheck.lean) concludes that
   any accepted comparison expression gives the same predicate result
   as the original word computation. A [finite interval check](../AsIf/Semantics/Filter.lean)
   permits different Boolean implementations of the same filter. The
   `Chain.verified` corollary takes target comparison operands as raw
   interchange words, keeping their interpretation inside Lean.

`make check replay` imports the proofs, checks the dependency whitelist
and replays `AsIf` in a fresh Lean kernel. The proof ends at the reflected
expression. Translation to and from compiler IR, the optimization pipeline,
machine instructions and the runtime FP environment need separate checks.

## LLVM experiment

```sh
make chain-ir chain-proof
opt -load-pass-plugin=build/AsIf.so -passes=as-if-cuts -verify-each \
    -S tests/llvm/chains.ll -o -
```

`as-if-cuts` is a separate opt-in [function pass](../llvm/AsIf.cpp).
It works backwards from either operand of `fcmp` through at most 32
single-use steps. A shared subexpression can remain as the new input.
The matcher accepts scalars or fixed-length vector splats in binary16,
BF16, binary32 or binary64. It skips strict FP functions, non-IEEE
denormal modes (including the binary32 mode for narrow inputs),
fast-math flags and explicit accuracy hints. An input that may be
undefined is frozen once before reuse.

A possibly undefined `bfloat` input is declined. LLVM 23.1.5 can lower the
new freeze through an instruction that flushes subnormals. Before this
limit, `2*x > 0` on a loaded BF16 value was wrong for all 127 positive
subnormals on an `avx512bf16` target. Unmodified LLVM is still wrong for 63
of them, and a declined fold keeps that. See the
[reproducer](compiler-audit.md#bf16-loads-that-llvm-flushes).

[Chain.h](../llvm/Chain.h) computes the three preimages using APFloat.
For an affine operation, form the midpoint (including a virtual neighbor
at overflow) and invert the exact formula in binary128 with rounding
toward −∞. This is a guess. Even in binary128 the inverse can lose
bits, and a tie may be open. Check the two neighbors using the original
operation in the original precision. Fall back to bisection if the
bracket is wrong. Root steps use a directed adjacent product directly.

For instance, the following are the complete ordered tests for two
binary64 expressions under nearest-even rounding. Constants after the
arrows are given as interchange words.

```
RN(RN(3*x) - 1) > 0   →   x > 0x3fd5555555555556
fma(3,x,-1) > 0       →   x > 0x3fd5555555555555
```

At the larger word, the exact product is halfway between 1 and its
successor. The split product rounds to 1. The fused operation returns
the positive difference. Contracting these instructions would change
the answer.

The [translation test](../tests/llvm/chains.py) runs 18 common cases in
each format, one additional half case and two additional BF16 cases
for every predicate, alternating the operand order. The BF16 arguments are
`noundef`, so the pass accepts them. It reads the resulting scalar IR into `Chain.Code` and supplies independent integer
midpoint witnesses for the source operations. The kernel accepted all
1,200 instances. Six negative controls require rejection of a perturbed
path, a zero guard that drops valid negative inputs, a wrong RMS bound,
the split bound used for FMA and two bounds from double rounding.
The generated files in `build/` retain
the inputs, output and kernel checks. SHA-256 on LLVM 23.1.5 / Lean 4.37.0:

```
dfd53671ffb29a794dfa3495c365efc7654518e1991539109439a755c0fcbc86  chains.ll
db5cf9813ac381e6526003b16871cd9a1c2695978f8cbc8abcd96292d19b3dd2  chains.after.ll
a68f737b3df592a4fef17cea8344964a616ef7767abdb48f9d6f3e6726336b42  CheckChains.lean
```

These instances rely on the correspondence between the generated
source and its Lean operations, LLVM's reading of literals, and the
restricted Python parser. Neither LLVM poison semantics nor full vector
and machine execution are in this proof. [IR tests](../tests/llvm/chains.ll)
exercise vector splats, shared inputs, freeze and refusal cases.

## What the machine did

`make chain-native` compiles the same scalar functions on Linux x86-64
with `llc -O3 -mcpu=native -relocation-model=pic`. A [separate caller](../tests/llvm/chain_native.py)
uses the raw word ABI to pack the 16 predicate answers into one mask.
The [driver](../tests/llvm/chain_native.c) predicts the mask from the
three input edges in the checked witnesses. This tests a finite set of
compiled expressions using thresholds shared with the reflection check.
For those expressions it tries every half and BF16
input word. For each binary32 and binary64 expression it uses 262,144
generated words and 103 probes around edges, infinities and signed zeros.
MXCSR has nearest rounding, gradual underflow and masked exceptions.

On the Ryzen 9 9950X, all 11,996,796 input/expression pairs agreed for
`as-if-cuts`. BF16 values were passed as arguments, never loaded by the
tested function. Stock compilation agreed for half, binary32 and binary64.
For BF16, there were **7,170** disagreements, including **two** that
remained with `-mattr=-avx512bf16`. These counts refer to masks, so a
change to several predicates at the same input counts once.

* For `sqrt(x/320) ≤ 0` at `x=0x00a1`, division gives a little more
  than half of the least BF16 subnormal. The exact BF16 quotient is 1
  in subnormal units and the comparison is false. The native source
  path converts the binary32 division result with `vcvtneps2bf16`,
  gets zero and returns true.
* All operands here are **normal** BF16 values:
  `fma(0x3fc0, 0x3f83, 0x1780) > 0x3fc4`. In real numbers the product
  is `1.5 · (1 + 3/128) = 196.5/128`, exactly halfway between
  `0x3fc4` and `0x3fc5`. Adding `2⁻⁸⁰` puts it strictly above the
  midpoint. A binary32 FMA rounds back to the midpoint; either BF16
  conversion then rounds down to even. Even an intermediate binary64
  FMA would lose the addend. The second case uses `0x3080` (`2⁻³⁰`),
  which also disappears in binary32.

Disassembly shows `vfmadd213ss` followed by `vcvtneps2bf16` or a call
to `__truncsfbf2`. The driver independently evaluates a promotion model
in binary32 with and without [conversion flushing](bf16.md). Both
variants agree with the respective compiled source on the entire BF16
suite. The model must account for elimination of `x + (-0)` before
promotion. That identity is not another flushing conversion.

LLVM 23.1.5 [specifies the fused operation](https://github.com/llvm/llvm-project/blob/llvmorg-23.1.5/llvm/docs/LangRef.md#L17168-L17198)
with an approximation exception for `afn`, absent here. The
[scalar promotion code](https://github.com/llvm/llvm-project/blob/llvmorg-23.1.5/llvm/lib/CodeGen/SelectionDAG/LegalizeFloatTypes.cpp#L2878-L2905)
has a special binary64 path for half. Related issues include
[RISC-V half vector FMA](https://github.com/llvm/llvm-project/issues/236967)
and [double rounding on integer to BF16 conversion](https://github.com/llvm/llvm-project/issues/234750).
The observations concern this pinned toolchain and these specific forms.
Before timing a faster comparison against the compiled source, check that
the two agree on the workload.

```
d745511ff2efd6ccfa983025bb4215d6a88e8faae79f05c2859c2a786f58a344  chain-stock.o
a0ca3129eb7a47e6bd8d88fef7bd24715ba45159b3c99792bf2c536c6e0fea52  chain-cuts.o
8b10d5fa3409ca28c60fa3070d2230ff26b23412ce5f64f2ba28a5d6ea204d7f  chain-soft.o
```

## Prior work

[Bagnara et al.](https://arxiv.org/abs/1903.06119) describe Michel's exact
projections for monotone floating-point functions of one argument, for each
rounding mode, and extend them to library functions. That is the preimage
idea used here, applied there to constraint solving. A search found no
earlier compiler pass or Lean proof for chains of rounded steps. That
question is unresolved.
