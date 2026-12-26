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
of its row in the order of the source. Equal rounded steps also require the same
contraction choices. Loads along a row become a transpose in
registers. No source change, flag or annotation is needed.

A user would notice the pass in a program that spends its time in plain nested loops like this
one and is built without `-ffast-math`. A program that may be built with `-Ofast` is faster with that,
and one that calls a BLAS library has no such nest.

**Result.** On a Ryzen 9 9950X, unmodified llama2.c (stories15M, one
thread) matched the logits of stock Clang. The pass ran **3.7 to 3.9
times as fast with AVX2** and 4.0 to 4.1 times with AVX-512 against
the faster ordered-reduction build. That build can round differently.
Against plain Clang it is 7.3 to 7.8 times, but plain Clang is slow
here for a reason of its own. `-Ofast` is faster still, with different
logits. The pass reaches 0.78 to 0.88 of its speed. No loss
blocked the [plan](../benchmarks/row-nest-plan.md). [All results](#results).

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
thirds, a clamped sum of 16-bit words became clearly slower on SSE2. That limit also gives up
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

Two sessions of the [plan](../benchmarks/row-nest-plan.md), which was fixed first, on CPU 11 and CPU 14 of a Ryzen 9 9950X at `a545ed18`,
one thread. The [reader](../benchmarks/row_nest_evidence.py) replays them from the archives, and `--show` prints every comparison. A range covers
the medians of all cells: three seeds, two link orders, two sessions.

**Whole programs.** The [driver](../benchmarks/row_nest.py) compares
`pass` directly to `stock`. It records differing words from other
builds in `baseline_other_words` and applies their initial XOR difference
after timing. Equal harness hashes can therefore mean that another
build repeated its own distinct output. The [program plan](../benchmarks/row-nest-plan.md)
uses eight measured tokens of stories15M and checks the tokens and
last logits during timing. This test does not measure a serving system.

| Program | Target | `stock` | `ordered` | `gcc` | `-Ofast` |
|---|---|---:|---:|---:|---:|
| llama2.c, stories15M | x86-64-v3 | 7.33 to 7.62 | 3.72 to 3.89 | 4.11 to 4.34 | 0.78 to 0.84 |
|  | `znver5` | 7.52 to 7.81 | 3.96 to 4.08 | 4.17 to 4.32 | 0.84 to 0.88 |
|  | x86-64 | 3.73 to 3.78 | 3.50 to 3.55 | 3.73 to 3.77 |  |
| llama2.c, stories110M | x86-64-v3 | 6.85 to 7.18 | 3.38 to 3.61 | 3.55 to 3.69 | 0.75 to 0.77 |
|  | `znver5` | 7.24 to 7.51 | 3.63 to 3.83 | 3.72 to 3.96 | 0.82 to 0.89 |
| Darknet, character RNN | x86-64-v3 | 7.51 to 8.25 | 3.66 to 4.10 | 3.83 to 4.43 | 0.69 to 0.77 |
|  | `znver5` | 7.57 to 8.11 | 3.70 to 4.19 | 3.89 to 4.19 | 0.76 to 0.82 |

- **Quote the lower of `ordered` and `gcc`.** Stock Clang keeps one scalar chain when the target can fuse, which is why it loses by twice as
  much. On x86-64 without fused operations the three are close.
- **`-Ofast` is faster than the pass** in all of these, because it may split a row over many lanes and needs no transpose. It changes the
  logits. With OpenBLAS's `sgemv` in place of `matmul`, which changes them too, llama2.c at `znver5` is slower: the pass runs at 1.10 to 1.14
  of its speed.
- The lowest 95% bound of a primary comparison is 3.69 at x86-64-v3 and 3.93 at `znver5`. The plan asked for 1.5.
- Darknet's weights are random. They set its text, not its time.

**One call of R's `kmeans_Lloyd`**

| Data | Target | `stock` | `ordered` | `gcc` |
|---|---|---:|---:|---:|
| 3 centres, 2 columns | x86-64-v3 | 0.87 to 0.99 | 1.36 to 1.46 | 1.37 to 1.87 |
|  | `znver5` | 0.98 to 1.04 | 1.28 to 1.37 | 1.42 to 1.74 |
|  | x86-64 | 0.93 to 0.95 | 1.19 to 1.39 | 1.45 to 1.78 |
| 8 centres, 4 columns | x86-64-v3 | 0.98 to 1.00 | 1.47 to 1.78 | 1.78 to 1.88 |
|  | `znver5` | 0.98 to 1.03 | 1.17 to 1.56 | 1.74 to 2.02 |
|  | x86-64 | 0.96 to 1.01 | 1.18 to 1.52 | 1.79 to 2.14 |
| 16 centres, 8 columns | x86-64-v3 | 2.05 to 2.45 | 2.85 to 3.60 | 2.57 to 3.47 |
|  | `znver5` | 2.43 to 2.84 | 3.68 to 4.12 | 2.80 to 3.36 |
|  | x86-64 | 1.57 to 1.80 | 1.83 to 2.60 | 2.56 to 2.63 |
| 32 centres, 16 columns | x86-64-v3 | 3.84 to 3.98 | 4.90 to 5.12 | 3.70 to 3.82 |
|  | `znver5` | 4.72 to 4.82 | 5.55 to 5.79 | 3.93 to 4.01 |
|  | x86-64 | 1.89 to 2.26 | 2.23 to 3.16 | 2.45 to 2.53 |
| 100 centres, 32 columns | x86-64-v3 | 5.15 to 5.34 | 6.58 to 6.82 | 3.84 to 3.93 |
|  | `znver5` | 7.35 to 7.46 | 7.91 to 8.09 | 4.38 to 4.49 |
|  | x86-64 | 2.26 to 2.49 | 2.49 to 3.42 | 3.36 to 3.39 |
| 256 centres, 64 columns | x86-64-v3 | 7.94 to 8.01 | 7.89 to 7.98 | 7.36 to 7.48 |
|  | `znver5` | 11.73 to 12.06 | 11.86 to 11.98 | 9.92 to 10.01 |
|  | x86-64 | 4.07 to 4.11 | 4.12 to 4.15 | 4.12 to 4.16 |

With few centres the nest is entered once for each point and does little in it. There the gain over `stock` is nothing, and 3 centres of 2 columns lose up
to 13%. With 100 centres of 32 columns `-Ofast` gives nothing either, because it cannot load a column-major row in one piece: the pass runs at 6.6 to 8.0 times its speed.

**Kernels.** 18 nests, 205 combinations of nest, target and shape. Speed of `pass` against the best strict build of each:

| Shape | Nests | x86-64 | x86-64-v3 | `znver5` |
|---|---|---:|---:|---:|
| 64 rows of 64 | 15 of floats and doubles | 1.4 to 4.8 | 2.1 to 5.1 | 2.4 to 7.6 |
| 256 rows of 256 | floats, nearest row | | 5.6 to 5.9 | 5.8 to 6.1 |
| | doubles | | 3.2 to 3.3 | 3.9 to 4.2 |
| 128 rows of 512, 4,096 elements apart | the same three | | 3.2 to 5.6 | 2.7 to 6.1 |
| 64 rows of 8 | all but Pearson's hash | 1.0 to 2.5 | 0.91 to 2.6 | 0.86 to 3.5 |
| 1 to 3 rows of 256 | the same three | | 0.50 to 0.52 | 0.49 to 0.53 |
| 2,048 rows of 8,192, 64 MiB | floats | | | 3.8 to 4.0 |

With one to three rows the old nest runs, so the pass is as slow as `stock`.

**Losses.** 62 kernel comparisons and 2 of k-means lost in at least one cell. All are of the kinds that the plan expected: nests of one to three rows or of 5 by 16,
64 rows of 4 or 8 doubles, and Pearson's hash against GCC where the pass does nothing: in rows of 8, and on SSE2. No loss was unexpected, and none blocked.

**What placement does.** The pass leaves the clamped sums on SSE2 alone, so `stock` and `pass` have the same instructions there. The ratio is still
1.00 to 1.18. So a difference of that size between two link orders says nothing about the pass.

Ten parts were repeated because other programs used the host, eight of them in the first session of the programs. Four of these eight were
caused by our own tests in another workspace. The archives list each with its reason.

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
