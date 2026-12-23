# Strict reductions with rows side by side

[Pass](../llvm/RowNest.cpp) ·
[Proof](../AsIf/Optimizations/RowNest.lean) ·
[Tests](../tests/kernels/row_nest.py) ·
[Refinement queries](../tests/llvm/row_nest_refine.py) ·
[Plan](../benchmarks/row-nest-plan.md)

```c
for (i = 0; i < d; i++) {     // matmul in llama2.c
  float val = 0.0f;
  for (int j = 0; j < n; j++) val += w[i * n + j] * x[j];
  xout[i] = val;
}
```

Without `-ffast-math` a compiler must add the products of a row in order. So Clang and GCC run
one chain of additions, each waiting for the last. But rows do not depend on each other. `RowNest`
runs the chains of up to 16 rows side by side, one row in each lane. Each lane does the additions
of its row in the order of the source, so the bits stay. Loads along a row become a transpose in
registers. No source change, flag or annotation is needed.

A user would notice the pass in a program that spends its time in plain nested loops like this
one and is built without `-ffast-math`. A program that may be built with `-Ofast` is faster with that,
and one that calls a BLAS library has no such nest.

**Result.** *pending*

The idea is old: outer-loop vectorization, and the register tiles of any BLAS. LLVM is working on
outer loops now ([below](#path-to-llvm)). We found no compiler that does this to such a nest by
itself, which is not proof that there is none.

## Contract

The result has the bits of plain Clang at the same flags, except the sign and payload of a NaN, which
LLVM leaves open. A program that reads those bits of a NaN may see others.

This holds for `-ffp-contract=on`, the default, where `a * b + c` is one `fmuladd` and fuses in the same
places, and for `-ffp-contract=off`. It is not claimed for `-ffp-contract=fast`. There the backend decides
which separate products and sums to fuse, and it may decide differently for vectors.

Lean proves, for any step function, any state and any rest of the outer body:

- `transposed`: the two shuffles of `log2` rounds give each row its elements.
- `kernel`: a tile gives each row the state of its own inner loop, for any split into whole steps and rest.
- `apart`, `own_apart`: if the tests pass, no store of a row changes what a later row of the tile
  reads.
- `narrow`: if the index at the corners fits its type, it fits everywhere.
- `row_nest`: with all this, tiles of any sizes up to 16 leave the memory and the carried values of the
  source. The last tile may start early and compute some rows again. Their lanes are not used.
- `in_bounds`: no load runs that the source would not run.

The proof covers the arithmetic, the addresses and the order. It does not cover poison or the C++
of the pass. That gap was real: the pass once compared its two counts as values of the compiler to
tell rows from columns. In a square nest both are the same value, so the test for overlap saw only the
first element of the output, and an output that overlapped an input could give wrong results. The proof was
right about the test it described. Random tests had missed it because they passed the two counts
apart, and Alive2 because tiles of two rows need four rows to show it. Both now cover it.

Poison needs care of its own. In `if (c) q[i] = s;` the address `q` may be poison when `c` is false. The pass
once froze only the answer of all its tests. But "no" and poison is poison, so a freeze may turn a "no" from
the test of another store into a "yes". Now every start and stride is frozen before its first use, once, so the
tests and the kernels see the same defined value. Alive2 refutes the old form. No run on real numbers can.
An `undef` that enters two such expressions may still give them different values. Both matter only for
addresses, and a load or store through an address that is `undef` has no defined behaviour in the source.

## What the pass accepts

An innermost loop of one block that has a parent loop. Its states are one to eight values that start
anew in each row, of `float`, `double` or integers of 8 to 64 bits. Their step may be any plain
arithmetic without a call, a division of integers or a memory write: sums, `fmuladd`, Horner's
rule, moving averages, clamps, hashes. Loads must be affine in the row and the column. The outer
body stays scalar and runs row by row after the tile, in the order of the source. So it may branch,
store several times, keep a running minimum, and call functions that touch no memory.

On entry the nest tests its counts, that an index of 32 bits does not wrap, and that no range it
writes overlaps one it reads. All products and ends are checked for wrap at 64 bits. If a test fails, the
old nest runs. An update in place, `y[i] += ...`, needs no test.

It declines volatile and atomic accesses, fences, other calls, exits from within, inner counts that
change with the row, every address space but the default, sanitizers, `strictfp`, `optsize`,
`noimplicitfloat`, and pointers that do not have 64 bits. It also declines reductions that may be
reordered and loops with a vectorizer hint, because there LLVM's own vectorizer applies. The pass once
took loops with `#pragma clang loop vectorize(enable)` or `omp simd`. Plain Clang reorders those sums, so
the bits differed.

The price of a tile comes from LLVM's cost model. It must be at most two thirds of the price of
its scalar steps, where a step costs its throughput or its chain of latencies, whichever is more. With
integer states it must be at most half, because the model rates short integer chains too high: with two
thirds, a clamped sum of 16-bit words ran at 0.81 times its speed on SSE2. That limit also gives up
gains, such as a byte hash on SSE2. Both limits were chosen on one CPU.

A plugin cannot see `-fno-vectorize`. `#pragma clang loop vectorize(disable)` on the inner loop works.

## Correctness

| Check | Covers | Does not cover |
|---|---|---|
| [Lean](../AsIf/Optimizations/RowNest.lean) | Every step, shape, tile and overlap | Poison, the C++ of the pass |
| `make row-nest` | 45 nests, 22,500 runs with input and output apart or anywhere in one buffer between unreadable pages, with subnormal words, infinities and NaN. 80 random nests, 26 controls that must keep their assembly, all nests in 6 modes that switch the pass off, 36 edits of the IR. `make row-nest-extended` adds x86-64-v3, `znver5` and 800 random nests | Other IR shapes. It is a sample |
| Alive2, [102 queries](../tests/llvm/evidence/row-nest-refine.jsonl) | The IR of whole nests of 2 to 5 rows and columns, mostly on bytes, two lanes, with loops expanded but nothing simplified, with poison, any overlap, and one undefined element. 68 nests are proved, all 25 planted defects refuted, 9 unknown after 110 s for each solver call: `distance` 3x2, `distance` 2x3, `distance` 3x3, `sum` 2x2, `fused` 2x2, `neighbours` 3x4 with `undef a2`, `neighbours` 3x4 with `undef a3`, `hash` 2x2 with `undef x0`, `neighbours` 2x4 with `undef x0` | Wide tiles, more undefined elements, and floating point: both such nests are unknown |
| [Planted defects](../tests/mutations.py) | 17 in the pass, all caught. It once had five of them: `square`, `freeze`, `pragma`, `x32` and `far-rows`. For `freeze` the test looks at the IR, because only Alive2 can show a wrong result | |
| llama2.c | Equal logits, all bits, at three targets | |

## Results

*pending*. The [plan](../benchmarks/row-nest-plan.md) was fixed first.

## Limits

- Fewer than four rows gain nothing and pay for the tests.
- The outer body is not vectorized, so a nest whose rows are short gains less.
- Triangular nests, sparse rows and arrays of row pointers are left alone.
- The pass sees a nest within one function. If the reduction is a function of its own and is not
  inlined, there is no nest.
- One thread was timed.

## Path to LLVM

LLVM's outer-loop vectorizer is under construction. [#229223](https://github.com/llvm/llvm-project/pull/229223)
(merged) adds legality checks, without run-time tests for overlap. [#254132](https://github.com/llvm/llvm-project/pull/254132)
(open) adds interleaved accesses, not yet for loads inside the inner loop, and says that there is no cost
model yet. [#252843](https://github.com/llvm/llvm-project/pull/252843),
[#253643](https://github.com/llvm/llvm-project/pull/253643) and
[#252841](https://github.com/llvm/llvm-project/pull/252841) (open) handle strides and uniform values.
[#128202](https://github.com/llvm/llvm-project/pull/128202) (draft) opens the default path, where the user
asserts that accesses are parallel. State read on 2026-12-22.

A second vectorizer next to that one has no place upstream. What this study can give it, in order:

1. The case itself: strict reductions in the inner loop are legal and profitable to vectorize over the
   outer one, with the benchmark and the tests of this study.
2. Loads that are consecutive in the inner loop and strided in the outer one: a transpose in registers
   instead of a gather. This is where the time goes.
3. Run-time tests on entry for two loops: overlap over both counts, and the wrap of narrow indices, which
   llama2.c needs because Clang drops `nsw` from its index.
4. An outer body left scalar, one row at a time, which needs no if-conversion.
5. The latency of a strict chain in the cost model.

Contacting LLVM needs the maintainer's approval. Nothing has been sent.
