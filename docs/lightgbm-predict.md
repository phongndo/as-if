# Blocks of rows in LightGBM's `predict`

[Patch](../benchmarks/lightgbm/blocks.patch) ·
[Proof](../AsIf/Optimizations/TreeBlocks.lean) and [a second one](../AsIf/Optimizations/TreeBlocksWhole.lean) ·
[Tests](../tests/lightgbm_predict.py) ·
[Plan](../benchmarks/lightgbm-predict-plan.md)

**CLM-125e.** The model preserves each row's sequence of leaf additions.
The [archived comparisons](#tests) found no difference on their samples.
The frozen patch has a signed overflow in the block count and a separate
[counterexample with inconsistent class metadata](#limits). It failed both
confirming runs. There is no accepted speed claim or recommendation for upstream.

## Where the block count fails

An audit after the study found two distinct boundaries. Let `s = end - begin`
be a thread's share and `m = max_rows_` the block capacity. The
[patch](../benchmarks/lightgbm/blocks.patch) evaluates
`(end - begin + max_rows_ - 1) / max_rows_` in signed `int`. With positive
model feature count `f` the capacity is `min(128, floor(65536 / f))`.
For `f ≤ 512` it is 128.

- **C++ with 32-bit `int`.** The intermediate `s + m` first exceeds
  `INT_MAX` at `s = 2^31 − m`, or 2,147,483,520 rows for `m = 128`.
  Signed overflow here is undefined even though subtracting one would
  put the mathematical numerator back in range.
- **Explicit wrapping model.** [`numBlocks`](../AsIf/Optimizations/TreeBlocksWhole.lean)
  wraps the addition and subtraction separately and divides toward zero.
  At that first boundary the two wraps still yield 16,777,215 blocks.
  For `m = 128` the first wrong count follows at `s = 2^31 − 127`,
  or 2,147,483,521 rows. The wrapped numerator is −2^31. The model
  gives −16,777,216 blocks in place of +16,777,216.

Under that wrapping behavior the loop skips the share. With just one share
the caller can therefore set the output length without writing predictions.
No test used an input this large, and ordinary C++ guarantees no particular
outcome after signed overflow. A repair would widen the arithmetic to
`int64_t` **before** the addition. The patch stays as measured.

## Why the study stopped

The [plan](../benchmarks/lightgbm-predict-plan.md) records the rules used for each run.

- **First run, limit of 32 rows for each thread.** At the limit and just above, at least 1.05 was asked for. 20 trees of 31 leaves had 0.93 and 0.94 times the speed there with 8 threads, and 1.015 and 1.048 with one. A second program had 0.93 to 0.98 with 8 threads, and still 1.01 with 40 rows for each.
  One cell below the limit failed too, where LightGBM's own walk runs in
  both libraries. For 100 trees of 31 leaves, 64 rows and 8 threads the
  archived verdict says `FAILS`. The two lowest printed ratios are 0.93
  and 0.95. Rounding hides whether both fell strictly below 0.95.
- **Second and last run, limit of 32 rows and 4,800 rows times trees.** One cell below the limit blocks, although LightGBM's own walk runs there in both libraries: 15 trees, 319 rows for each of 8 threads, 2,552 rows in all. The ratios are 0.89 to 1.05, and four of twelve runs
  lie below 0.95. Two copies of one file, compared in the same way, have 0.94 to 1.05, with three of twelve below 0.95.
  By the plan such copies excuse no loss, but a cell whose copies lose twice in six runs measures nothing and gets longer samples. Our script for the verdict saw this cell twice: as "1,024 different rows", where the copies lost two of six runs, it said to repeat the cell with longer samples,
  and as "16,384", where they lost one, that the cell blocks. [Both were the same rows](#what-the-last-run-measured). The cell was not measured again. We stopped there.

No official session ran. All times here are exploratory, from one machine
(Zen 5) with GCC 14. `python3 -BO benchmarks/lightgbm_screens.py`
[reconstructs](../benchmarks/lightgbm_screens.py) the tables of the last
run and of lleaves from the [record](../benchmarks/evidence/lightgbm-screens.json).
The [reader tests](../benchmarks/test_lightgbm_screens.py) include a changed
ratio that must alter the verdict table. This checks the reported arithmetic
without rerunning the experiments.

## What the last run measured

The same C function with and without the patch, both compiled in the same way by us. **LightGBM's wheel, which users have, was not timed in this run.** In the first run our build without the patch had only 0.80 to 0.95 times the speed of the wheel in all six cells of 100 trees of 31 leaves with 8 threads.
With the other models or one thread it was mostly nearer. So a small gain with 8 threads, such as 1.08 below, may be a loss against the wheel. Neither the seeds nor the numbers of trees had been in the grid that set the limit. Cover types had been, California housing was a new data set. Each number says how many times as fast the call is with the patch, as the lowest of four medians: two places in memory, about 1,024 different rows
and up to 16,384 (4,992 for California), three seeds each. The rows are the first two sizes at which the new walk runs. Where one call needs more than 1,024 rows, the smaller number is that of one call, up to 5,496.

| Trees | Rows for each thread | Cover types, 1 thread | Cover types, 8 threads | California housing, 1 thread | California housing, 8 threads |
|---|---|---|---|---|---|
| 7 | 686 | 1.85 | 1.83 | 1.74 | void |
| 7 | 687 | 1.84 | 1.84 | 1.74 | void |
| 15 | 320 | 1.48 | 1.44 | 1.49 | 1.33 |
| 15 | 321 | 1.49 | 1.44 | 1.51 | 1.35 |
| 35 | 138 | 1.97 | 1.29 | 2.26 | 1.14 |
| 35 | 139 | 1.96 | 1.29 | 2.30 | 1.17 |
| 100 | 48 | 1.76 | 1.08 | 2.47 | 2.15 |
| 100 | 49 | 1.76 | 1.10 | 2.48 | 2.07 |
| 150 | 32 | 1.39 | 1.33 | 1.88 | 1.82 |
| 150 | 33 | 1.39 | 1.28 | 1.90 | 1.82 |

One row per thread below each threshold, LightGBM's own code runs in both
libraries. Pooling the 12 patch ratios in each of the 19 valid cells gives
medians between 0.97 and 1.03. Two cells have runs below 0.95. The first
blocks the study.

| Below the limits | With the patch | Two copies of one file |
|---|---|---|
| California housing, 15 trees, 319 rows, 8 threads | 4 of 12 | 3 of 12 |
| California housing, 35 trees, 137 rows, 8 threads | 1 of 12 | 1 of 12 |

**Cover types passed in every cell, and that does not change the verdict.** This half ran two hours after California, when the package had already ended. Below the limits none of its 120 runs is under 0.95. The weakest gain of the whole run is here: 1.08 times, with 100 trees, 48 rows for each of 8 threads and about 1,024 different rows. The rule asked for every cell of both.

**Two errors of this run.**

- One case was counted twice. California has only 5,000 rows. With 15 trees and 8 threads one call takes 2,552 to 2,568 of them, so "1,024 different rows" and "16,384 different rows" were the same rows under two names, at 319, 320 and 321 rows for each thread. The blocking cell is one of these. Counted as one cell it has the same share of losses, four of twelve.
- With 7 trees and 8 threads one call wants 5,480 to 5,496 rows of California.
  The calls read up to 496 rows past the end of the table. The reader excludes
  72 of the 1,440 run records, including 685 rows per thread below the limit
  and the two sizes marked void above. Matching answers cannot validate
  out-of-bounds accesses.

**An opinion that we formed after the result and cannot show:** the blocking cell is too noisy for this rule with blocks of the length that we used, because copies of one file lost almost as often. Its calls are the shortest of all 19 cells below the limits, 51 microseconds. But the length alone does not explain it:
California with 35 trees and 8 threads is noisy too, with calls of 95 microseconds, and cover types with calls of the same length is not. And the runs of the patch spread more than those of the copies in that cell, so a real cost is not excluded. Whoever takes this up again needs a new plan, with a measurement that can tell the patch from a copy
in such calls. It has to be tested on copies alone before the patch is timed.

## How it works

LightGBM takes one row through one tree at a time. For an ordinary numerical
split without missing values, the choice has this form.

```c++
while (node >= 0) node = values[feature[node]] <= threshold[node] ? left[node] : right[node];
```

The patch takes up to 128 rows through the same tree together, one level
after the other. It uses the comparison as an index into the right and
left child arrays. The intent is to avoid an unpredictable branch and
overlap work on different rows.

```c++
for (each row that is not in a leaf yet) {
    go_left = values[row][feature[node]] <= threshold[node];
    node = children[go_left][node];
    keep the row in the list if node is no leaf;
}
```

If both walks see the same features and choose the same children, each row
adds its leaves in tree order. This reasoning assumes the row is processed
and written to the correct output slot. The patch is C++ without intrinsics.

## Or compile the model

[lleaves](https://github.com/siboehm/lleaves) turns a model into machine code with LLVM, and is the first thing to compare with. Raw scores of 20,000 rows, one thread:

| Model | LightGBM | With the patch | lleaves, same bits | It compiles for | Pays from | lleaves, default | It compiles for | Pays from |
|---|---|---|---|---|---|---|---|---|
| 100 trees, 31 leaves | 41.6 ms | 14.4 ms | 5.1 ms | 5.5 s | 12 million rows | 5.4 ms | 3.0 s | 7 million rows |
| 300 trees, 31 leaves | 134.7 ms | 32.0 ms | 16.9 ms | 34.4 s | 45 million rows | 15.8 ms | 10.5 s | 13 million rows |
| 100 trees, 255 leaves | 90.3 ms | 24.8 ms | not finished | | | 77.3 ms | 106.0 s | never |
| 500 trees, 63 leaves | 411.5 ms | 111.7 ms | not finished | | | 70.2 ms | 149.9 s | 72 million rows |

This screen ran LightGBM main at `cb69ca3e` and an earlier form of the patch with the same loops, both built here. It was not repeated with the last form. "Pays from" is the number of rows after which compiling has cost less time than it saved, against the patched LightGBM. Against LightGBM as it is, the
two models with 31 leaves pay from 3 and 6 million rows, and with lleaves' default from about 2 million.

- The earlier screen also reports about 4 µs for lleaves and 20 µs for
  LightGBM on one row. The patch leaves such calls on the original path.
- The break-even estimates assume the same per-row cost over repeated calls
  with the same compiled model. Model changes can require another compilation.
- **Same bits** in the table refers to raw scores with one block
  (`fblocksize` at least the number of trees). This was checked on 20,000
  rows for each of the two completed 31-leaf models. The two larger models
  did not finish compiling in the allotted time. Their results are unknown.
  The default used blocks of 34 trees and differed on 79% of the rows
  for the first model.

[treelite](https://github.com/dmlc/treelite)'s own predictor GTIL had the same bits, and was 1.8 to 3.3 times slower than LightGBM on five models. Its compiler, tl2cgen, was not measured.
Intel's daal4py converts LightGBM models too, does not promise equal results, and was not measured.

## Which calls take the new walk

The changed table entry points include NumPy, pandas, Arrow, CSR and CSC
inputs for values, raw scores and leaf numbers. They require a model that
casts to `GBDT`, at least one feature, no linear tree, no prediction early
stopping and no request for contributions. The following guards apply
before running the walk. The row count per thread in these guards is
`floor(num_rows / OMP_NUM_THREADS())`.

- **At least 32 rows for each thread.** Each tree costs a block some time that does not depend on its rows, and with 16 rows that was more than the block saved.
- **Rows for each thread times selected trees is at least 4,800.** The
  selected iteration range matters. For 150, 100 or 20 trees the minimum
  is 32, 48 or 240 rows per thread respectively.
- **At most 1,024 model features.** The patch uses `MaxFeatureIdx() + 1`.
  A buffer holds up to 65,536 feature values and must fit at least 64 rows.
  Validation of the input column count is a separate check.

The old walk handles calls outside the limits. Fewer than 32 rows per
thread bypasses the block predictor. Other calls can acquire a lock and
scan the model for linear trees before returning to the old walk. The
blocking cell takes that route. The screen did not isolate its cost.

**The number of distinct rows mattered in the tuning screen.** This used
the earlier patch with only the 32-row cutoff. Repeated branch patterns
and cache reuse are possible explanations. In
our screen with 8 threads, 32 rows for each and 20 trees of 31 leaves, the patch had 0.87 times the speed with 1,024 different rows and 1.09 times with 16,384. With 50 trees and 128 rows it had 1.49 and 2.37 times. A user who predicts
new rows may see different behavior. The limits came from the worse ratio.

**A possible alternative limit emerged only after the scan.** The plan
used rows times trees because the study expected few trees to gain least.
The single-tree case reached 1.3 times at 32 rows per thread. From 64 rows
per thread, all scanned models with 1 to 50 trees reached at least 1.15
times. A cutoff of 64 would reuse the data that suggested it. The study
kept the planned rule and never tested the alternative on new data.

**What else keeps the old code**: early stopping, contributions, linear trees, the C functions for a single row, `predict` on the name of a file, and the command line.

The new walk lives in a separate file. Compare the old objects with
[`changed.py`](../benchmarks/lightgbm/changed.py) after rebuilding. Our GCC
14.4.0 build also changed existing symbols in `c_api.cpp`, including prediction
entry points, dataset constructors and code on cold paths. The comparison
checks bytes and references. A count of changed symbols cannot tell us how
much of the time comes from the walk.

**A compiler can reintroduce branches.** [`jumps.py`](../benchmarks/lightgbm/jumps.py)
tracks comparison results within the innermost x86-64 loops in two
`Descend` specializations. With a mask the checker found jumps in the
GCC builds. With indexed child arrays it found none for GCC 13.5, 14.4,
15.3 and 16.2 and Clang 21.1, 22.1 and 23.1 at `-O2`, `-O3` and
`-O3 -funroll-loops`. All six Clang 18.1 attempts failed to compile
according to `trees-68-jumps48.log` in the [archive](../benchmarks/evidence/lightgbm-screens.json).
This disassembly check cannot rule out every data-dependent branch.

**Open questions.** Nodes for categories call LightGBM's own decision
function. Their cost was not isolated. The study also left vectorizing
the row walk for future work.

**The place of the result can matter more than the code.** LightGBM adds every tree directly to the array of the caller. In a call with 8 rows and 8 threads, all threads write to one or two cache lines for every tree. In a screen
the unchanged code took 738 to 930 ns for a row, 26% more at the worst offset in the line than at the best, with 100 trees of 31 leaves. With 30 rows it was 2%. The patch does not change this, because such calls keep the old code. A sum for
each thread, or an array that begins at a cache line with one line for each thread, would be a separate improvement. We did not try it.

## What is proved

[`TreeBlocks.lean`](../AsIf/Optimizations/TreeBlocks.lean) and
[`TreeBlocksWhole.lean`](../AsIf/Optimizations/TreeBlocksWhole.lean)
separate the abstract walk, split decisions, partitioning and arithmetic.
The row and block counts use natural numbers except in the explicit
wrapping model.

- `block_eq_serial` equates a walk of any fixed number of levels to
  independent walks when the live list contains each non-leaf row exactly
  once and no others.
- `compact_eq_level` proves in-place compaction when the write cursor never
  starts ahead of the read cursor. `forward_order_matters` shows a variant
  which overwrites an unread row.
- `serial_ends` and `Tree.ends` give termination when each child is a
  negative leaf identifier or a larger internal node within bounds.
- `sums_in_order` and `predict_block` preserve each row's fold in tree
  order, including trees with a single leaf. The two sides use the same
  addition, which may round.
- `flat_eq_stock` proves equality of the Boolean child decisions for
  numerical nodes that send NaN to a fixed side or read it as zero,
  excluding nodes with zero as missing. It assumes that a comparison
  with a NaN feature is false. Under those same node restrictions
  `no_nan` reduces the decision to the comparison for non-NaN features.
  `wrong_rule_differs` gives a NaN case where that reduction fails.
- `cut_covers` gives coverage for a positive block count. Monotonicity
  (`cut_mono`) keeps the half-open intervals disjoint. `cut_size` and
  `block_fits` bound each block by the buffer capacity for the mathematical
  ceiling count.
- `no_small_block` gives at least 32 rows per share and block when the
  floor share is at least 32 and the capacity is at least 64.
- `num_blocks_fits` proves the [wrapping model](#where-the-block-count-fails)
  correct through `s + m = 2^31` for nonnegative `s` and positive `m`.
  `num_blocks_lost` gives a nonpositive result above that boundary for
  `s ≤ 2^31 − 1` and `0 < m ≤ 1024`.

**Open obligations.** These proofs leave the source, generated machine
code, handling of categories and zero as missing, feature buffers, thread
scheduling, output strides, class metadata and transformations after the
sum outside the model. `wrap32` gives no guarantee about signed overflow in C++.

## Tests

[`tests/lightgbm_predict.py`](../tests/lightgbm_predict.py) compares the
dtype, shape and bytes of each returned array. The release runs use the
wheel as reference. The optional build of main uses unpatched main as
reference. The driver suppresses warnings and covers these cases.

- random models made to be awkward: trees with a single leaf, chains of 70 levels, thresholds next to zero, the largest numbers, all three rules for missing values, categories, several
  classes, averages and transformed outputs, with 1 to 1,000 columns,
- random tables with NaN, infinities, subnormal numbers and values next to every rule, in nine forms, with 1 to 400 rows and 1 to 4 threads, and in every form tables that are too narrow or too wide,
- trained models, also with linear trees and DART, and
- dispatch near the limits, using a special library that raises an error
  when the block predictor runs.

Use `build/lightgbm/venv/bin/python tests/lightgbm_predict.py` after the
[build](../benchmarks/lightgbm/build.sh). The unfiltered `--defects`
option plants 30 errors, one at a time. Check for all 30
verdicts. A misspelled name in a filtered invocation can select no tests.
`--own pass` and `--own again` run five files of upstream Python tests.
Those require `benchmarks/lightgbm/build.sh main`, which also builds
against LightGBM at `cb69ca3e`.

**A missing row escaped the first test.** Reusing a buffer can leave the
correct answer in a row that the implementation never wrote. Prefilling
floating outputs with NaN reveals an unwritten entry when the expected
bytes differ from that sentinel. The short defect suite still divided rows
evenly. The [regression](../tests/lightgbm_predict.py) now splits 321 rows
between two threads for a 30-tree model. Dividing before multiplying loses
the final row. The test also exercises sparse inputs wider than the model.

**What the archive supports.** The [logs](../benchmarks/evidence/lightgbm-screens.json)
`trees-69-equality48.log` and `trees-70-defects48.log` identify the frozen
patch and an older test driver (SHA-256 starting `738fe6c3`). They report
8,671 matching results for each of four release builds and the patched
main build, on 240 random and 12 trained models. A trap build attributed
4,497 of the 8,671 to the new path. All 441 dispatch checks agreed and
all 28 defects in that suite were detected. Each of the four upstream
test summaries reports 1,048 passed, 151 skipped, 12 expected failures,
4 unexpected passes and 564 warnings.

The later account reports 13,211 matching results per release build,
441 matching dispatch checks and 30 detected defects with GCC 14.4.0 on
x86-64. The archive has no matching log for this stronger driver. Neither
account tests the overflow boundary or changes the [timing decision](#why-the-study-stopped).

**LightGBM's tests with small models stall on a busy machine, with either library.** In our first rounds of these tests, `test_pandas_with_numpy_regular_dtypes` took much longer with the patch each time, once for several seconds, and never without. These rounds are not kept. That looked like a fault of the patch, and we stopped until the cause was known:

- 1,194 repeats of the test alone showed no stall, with either library. They lacked the tests that run before it.
- So we ran the suite in its real order up to this test, for both libraries side by side, and counted every parallel region. In 121 rounds each test entered `predict` equally often with both, 924 times in all and always with 2 threads.
- On a quiet machine the test took 0.05 s in all 66 rounds. With other programs running it stalled once in 22 rounds, that time without the patch.
- With a busy program on one of its two CPUs every round stalled, with both libraries, for up to more than a minute.

CPU contention during training is a plausible cause of the stalls.
The follow-up runs did not reproduce an effect specific to the patch.

**A few small tests of training take another time with the patch when the whole suite runs.** The machine code of training is the same, apart from functions that make data sets, where the compiler placed code differently or a line number changed. But over 33 rounds each
on a quiet machine `test_multiple_feval_cv` took 15.2 ms with the patch and 11.4 without, and `test_refit_with_one_tree_binary_classification` 4.1 and 5.6. All 256 tests together took 5.38 and 5.45 s. Before the next run we wrote down three explanations with their predictions.
That run had four libraries side by side: with the patch and without it, each at two places in memory. We looked at the eight tests that had differed most.

| Explanation | It predicts | Found |
|---|---|---|
| The place of the code | The unpatched library at its two places differs as much | In part: 0.88 to 1.17 in the suite |
| What the tests before leave in memory | The difference is gone when only these eight tests run | Yes: 0.96 to 1.04 at both places, 33 rounds |
| The patch itself | Both patched libraries are slower by the same amount, in the suite and alone | No |

In the suite some differences do go with the patch, at both places: `test_multiple_feval_train` took 1.16 and 1.13 times as long, `test_refit_with_one_tree_binary_classification` 0.68 and 0.60 times, over 16 rounds. With only the eight tests they are gone. So they depend on what ran before.
The largest difference of the first run did not repeat: `test_multiple_feval_cv` took 1.13 times as long at one place and 0.99 at the other.
We did not find out what that is, and we do not claim that a program that trains and predicts keeps its time. Over the 140 tests above 1 ms the median is 0.997, with 7 more than 10% slower and 9 more than 10% faster.

## Prior art

Walking multiple rows at once is an established method. This study
contributes a comparison within LightGBM, a conditional proof of order
preservation, and counterexamples to the scope of the patch.

- Asadi, Lin and de Vries ([2012](https://arxiv.org/abs/1212.2287)) replaced the branches by index arithmetic and walked several rows at once, to hide the time of memory. That is the closest method.
- QuickScorer (SIGIR 2015), its vector and block forms (2016) and RapidScorer (KDD 2018) keep bit masks of leaves instead of walking. They fit small trees, up to 64 leaves in one word.
- TreeWalker ([2026](https://arxiv.org/abs/2610.03939)) reads LightGBM's models and walks groups of rows through a tree together, if they share the values of some columns. Its authors report the bits of treelite's GTIL when the order of the trees is kept, and compare with production libraries only within a bound for rounding.
- [A study of 2023](https://arxiv.org/abs/2302.04430) notes that LightGBM predicts rows in parallel and without vectorization.

We searched LightGBM's issues and pull requests on 2026-12-23. `PredictRawBatch`, `QuickScorer`, `branchless` and `predict vectorized AVX` had no hits, and `predict SIMD` had one, the pull request for CUDA. The open issues about
speed are [2791](https://github.com/lightgbm-org/LightGBM/issues/2791), [6184](https://github.com/lightgbm-org/LightGBM/issues/6184) (a slow random forest) and
[7326](https://github.com/lightgbm-org/LightGBM/issues/7326) (Python's part of `predict`), and none proposes this. We found no work that compares its bits with those of LightGBM's own `predict`. That does not show that there is none.

## Limits

- Local timing comparisons used one machine (Zen 5), GCC 14 and plain
  x86-64 for the source builds. The release wheel used GCC 12.2.1.
  Times on Arm, with MSVC and with other caches are unknown.
- The raw leaf accumulation uses additions in tree order. On an Apple M5 Pro with Clang 23.1.5 no byte differed in 3,726 results of nine trained models, with 1 and 4 threads and tables of `float64` and `float32` in both orders. The random models, sparse tables and
  LightGBM's own tests did not run there. LightGBM's build finds OpenMP on a Mac only in Homebrew's folder or on the paths of the compiler.
- At most 8 threads, on one L3 cache.
- [Issue 7438](https://github.com/lightgbm-org/LightGBM/issues/7438) (open): LightGBM does not check the child numbers of a broken model file. The new walk does not check them either.
- The audit reports different answers for a malformed model with `num_class=3`
  and one tree per iteration. The patch strides between rows inside a block
  by trees per iteration while the original API uses the class count.
  The study assumes those counts agree. The archive lacks a regression
  case for this inconsistent file.
- More memory for each thread, where LightGBM keeps one row. For NumPy and pandas tables it is a block of rows, at most 512 kB. For CSR, CSC, Arrow and tables of pointers to rows it is also every pair of column and value in these rows, 16 bytes each.
  In a full table these pairs need more than the block, and the model
  width alone does not bound their storage for wider inputs.
- [Pull request 7431](https://github.com/lightgbm-org/LightGBM/pull/7431) (open) changes the buffers of the old code, next to the lines that this patch changes.
- The patch leaves out the build files of the R package and of Visual Studio, which need the name of the new file. The source of the release does not contain them.
- The patch adds 422 lines and removes 17.
