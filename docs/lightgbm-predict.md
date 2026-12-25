# Blocks of rows in LightGBM's `predict`

[Patch](../benchmarks/lightgbm/blocks.patch) ·
[Proof](../AsIf/Optimizations/TreeBlocks.lean) and [a second one](../AsIf/Optimizations/TreeBlocksWhole.lean) ·
[Tests](../tests/lightgbm_predict.py) ·
[Plan](../benchmarks/lightgbm-predict-plan.md)

**Calls of LightGBM's `predict` that take this patch's new walk get faster and return the same bits, with one error below, but the patch failed its own confirming run twice. Nothing on this page is a recommendation for upstream.**

**An error of the patch, found by an independent audit after the study had ended.** From 2^31 - 127 rows for one thread on, the call reports success and writes no predictions. `Predict` counts the blocks in 32 bits, and that sum overflows.
Fewer rows for each thread, or more threads, do not reach it, and LightGBM without the patch is right there. The repair is to count in 64 bits. It is not in the patch here, which stays as it was timed. Our tests have no input of that size, and
our first proof counted in whole numbers without a limit. [The second](#what-is-proved), from the audit, has the 32 bits and shows the error.

The rules were written before each run:

- **First run, limit of 32 rows for each thread.** At the limit and just above, at least 1.05 was asked for. 20 trees of 31 leaves had 0.93 and 0.94 times the speed there with 8 threads, and 1.015 and 1.048 with one. A second program had 0.93 to 0.98 with 8 threads, and still 1.01 with 40 rows for each.
  One cell below the limit failed too, where LightGBM's own walk runs in both libraries: 100 trees of 31 leaves, 64 rows, 8 threads, with two of six runs below 0.95.
- **Second and last run, limit of 32 rows and 4,800 rows times trees.** One cell below the limit blocks, although LightGBM's own walk runs there in both libraries: 15 trees, 319 rows for each of 8 threads, 2,552 rows in all. The ratios are 0.89 to 1.05, and four of twelve runs
  lie below 0.95. Two copies of one file, compared in the same way, have 0.94 to 1.05, with three of twelve below 0.95.
  By the plan such copies excuse no loss, but a cell whose copies lose twice in six runs measures nothing and gets longer samples. Our script for the verdict saw this cell twice: as "1,024 different rows", where the copies lost two of six runs, it said to repeat the cell with longer samples,
  and as "16,384", where they lost one, that the cell blocks. [Both were the same rows](#what-the-last-run-measured). The cell was not measured again. We stopped there.

No official session was run, and none will be. All times here are exploratory, from one machine (Zen 5) with GCC 14, and so no evidence. The output of the screens behind the numbers on this page is in one [record](../benchmarks/evidence/lightgbm-screens.json),
and [`lightgbm_screens.py`](../benchmarks/lightgbm_screens.py) makes the tables of the last run and of lleaves from it.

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

One row fewer, and LightGBM's own code runs in both libraries. There the medians of 19 cells lie between 0.97 and 1.03. Two of these cells have runs below 0.95, the first is the one that blocks:

| Below the limits | With the patch | Two copies of one file |
|---|---|---|
| California housing, 15 trees, 319 rows, 8 threads | 4 of 12 | 3 of 12 |
| California housing, 35 trees, 137 rows, 8 threads | 1 of 12 | 1 of 12 |

**Cover types passed in every cell, and that does not change the verdict.** This half ran two hours after California, when the package had already ended. Below the limits none of its 120 runs is under 0.95. The weakest gain of the whole run is here: 1.08 times, with 100 trees, 48 rows for each of 8 threads and about 1,024 different rows. The rule asked for every cell of both.

**Two errors of this run.**

- One case was counted twice. California has only 5,000 rows. With 15 trees and 8 threads one call takes 2,552 to 2,568 of them, so "1,024 different rows" and "16,384 different rows" were the same rows under two names, at 319, 320 and 321 rows for each thread. The blocking cell is one of these. Counted as one cell it has the same share of losses, four of twelve.
- With 7 trees and 8 threads one call wants 5,480 to 5,496 rows of California. The calls read up to 496 rows past the end of the table. All libraries read the same memory and gave the same answers, but these cells count for nothing. The table calls them void.

**An opinion that we formed after the result and cannot show:** the blocking cell is too noisy for this rule with blocks of the length that we used, because copies of one file lost almost as often. Its calls are the shortest of all 19 cells below the limits, 51 microseconds. But the length alone does not explain it:
California with 35 trees and 8 threads is noisy too, with calls of 95 microseconds, and cover types with calls of the same length is not. And the runs of the patch spread more than those of the copies in that cell, so a real cost is not excluded. Whoever takes this up again needs a new plan, with a measurement that can tell the patch from a copy
in such calls. It has to be tested on copies alone before the patch is timed.

## How it works

LightGBM takes one row through one tree at a time. Every node is a branch that the processor has to guess, and a
wrong guess costs more than the node itself:

```c++
while (node >= 0) node = values[feature[node]] <= threshold[node] ? left[node] : right[node];
```

The patch takes up to 128 rows through the same tree together, one level after the other. The comparison becomes an index, so there is nothing to guess, and the
processor works on many rows at once while it waits for memory:

```c++
for (each row that is not in a leaf yet) {
    node = child[2 * node + !(values[row][feature[node]] <= threshold[node])];
    keep the row in the list if node is no leaf;
}
```

Every row still adds the same leaves in the order of the trees, so every result has the same bits. The patch is plain C++ without intrinsics.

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

- **If one model with small trees predicts many millions of rows, or if single rows count, compile it.** For one row lleaves takes 4 µs and LightGBM about 20 µs. The patch does not change that.
- For large trees, many models, or models that change, compiling costs more than it saves. The patch needs no compiler, no second file and no other call.
- **lleaves has LightGBM's bits only in one form**: raw scores, compiled with one block (`fblocksize` at least the number of trees). By default it adds up the trees in blocks of 34, and
  most of its results differ in the last bits (79% of the rows for the first model). With one block the two large models did not finish compiling in the short time that they had. How long they need is not known.
- "Same bits" was checked on these 20,000 rows of each model, nowhere else.

[treelite](https://github.com/dmlc/treelite)'s own predictor GTIL had the same bits, and was 1.8 to 3.3 times slower than LightGBM on five models. Its compiler, tl2cgen, was not measured.
Intel's daal4py converts LightGBM models too, does not promise equal results, and was not measured.

## Which calls take the new walk

`Booster.predict` and the C API for tables as NumPy, pandas, Arrow, CSR or CSC, for values, raw scores and leaf numbers, with any number of classes, missing values and categories.

A call takes the new walk if all three hold:

- **At least 32 rows for each thread.** Each tree costs a block some time that does not depend on its rows, and with 16 rows that was more than the block saved.
- **Rows for each thread times trees is at least 4,800.** That means 32 rows from 150 trees on, 48 rows with 100 trees and 240 rows with 20. LightGBM uses all cores unless told otherwise, so with 100 trees and 16 threads a call needs 768 rows.
- **At most 1,024 columns.** A block holds at most 65,536 values, so with more columns a call could be cut into blocks of fewer than 32 rows.

Otherwise LightGBM's own code runs. With fewer than 32 rows for each thread one comparison decides that. With more, the call first takes a lock and looks at every tree of the model. We did not measure that alone, and the cell that blocks is such a call. **So a model with more than 1,024 columns gains nothing**, whatever the number of rows. With 2,000 columns, 200 trees of 63 leaves and 32 rows LightGBM needed 12.3 µs for a row in one screen, with the patch and without it. With 1,000 columns it needed 10.8 µs, and 3.8 with the patch.

**A processor can learn the rows of a small benchmark.** If the same 1,024 rows come again and again, it remembers the branches of a small model, and LightGBM's own walk gets faster. The new walk has no such branches and stays the same. In
our screen with 8 threads, 32 rows for each and 20 trees of 31 leaves, the patch had 0.87 times the speed with 1,024 different rows and 1.09 times with 16,384. With 50 trees and 128 rows it had 1.49 and 2.37 times. A user who predicts
new rows is closer to the second number. The limits come from the worse one.

**The second limit is more careful than it has to be.** We chose its form, rows times trees, before we measured, because we thought that few trees gain least. That was wrong: a single tree gained 1.3 times at 32 rows for each thread.
What loses is few rows for each thread that repeat. In the same screen every model from 1 to 50 trees gained at least 1.15 times from 64 rows for each thread on. That rule would be simpler and would fit better, but we
saw it only in the data that it would have to explain, and nobody has tested it on other data. So we kept the form that we had fixed. It gives gains away: one tree with 128 rows for each thread would gain 2 times and keeps the old code.

**What else keeps the old code**: early stopping, contributions, linear trees, the C functions for a single row, `predict` on the name of a file, and the command line.

The new walk lives in a separate file. Compare the old objects with
[`changed.py`](../benchmarks/lightgbm/changed.py) after rebuilding. Our GCC
14.4.0 build also changed existing symbols in `c_api.cpp`, including prediction
entry points, dataset constructors and code on cold paths. The comparison
checks bytes and references. A count of changed symbols cannot tell us how
much of the time comes from the walk.

**A compiler can undo the gain.** The source has no `if` on the data, but that alone does not keep a compiler from making one. When the walk picked the child with a mask, GCC 13 to 16 made a jump of it at `-O2` and at `-O3`,
and half of the gain was gone. Now the comparison is an index into an array with the two lists of children. In that form GCC 13.5, 14.4, 15.3 and 16.2 and Clang 21.1, 22.1 and 23.1 make no such jump at `-O2`, `-O3` or `-O3 -funroll-loops`.
[`jumps.py`](../benchmarks/lightgbm/jumps.py) reads that from the machine code, and the build stops if there is one. Other compilers were not checked.

**Left on the table.** Nodes for categories call LightGBM's own decision function, so models with many of them gain less. Vector instructions could walk several rows in one register. That needs one
version for each processor, and we did not try it.

**The place of the result can matter more than the code.** LightGBM adds every tree directly to the array of the caller. In a call with 8 rows and 8 threads, all threads write to one or two cache lines for every tree. In a screen
the unchanged code took 738 to 930 ns for a row, 26% more at the worst offset in the line than at the best, with 100 trees of 31 leaves. With 30 rows it was 2%. The patch does not change this, because such calls keep the old code. A sum for
each thread, or an array that begins at a cache line with one line for each thread, would be a separate improvement. We did not try it.

## What is proved

[`TreeBlocks.lean`](../AsIf/Optimizations/TreeBlocks.lean) and [`TreeBlocksWhole.lean`](../AsIf/Optimizations/TreeBlocksWhole.lean) hold for any rule that picks a child and any addition, so for rounded sums too. The second comes from the audit. Rows and blocks are counted in whole numbers without a limit, except in the last point:

- `block_eq_serial`: the walk over the list of live rows takes every row as far as the walk of that row alone, for any number of levels.
- `compact_eq_level`: the loop that writes this list in its own place gives the nodes and the list of the model. `forward_order_matters` shows a wrong variant, which overwrites a row that it has not read.
- `serial_ends` and `Tree.ends`: if children have larger numbers than their parent, as LightGBM numbers them, every walk ends in a leaf. That a model file has such numbers is assumed, also in the next point.
- `sums_in_order` and `predict_block`: from the root to the sum, every row of a block has the sum that it gets alone, also with trees of a single leaf.
- `flat_eq_stock`: the rule without branches picks LightGBM's child, for nodes that send NaN to a fixed side and for nodes that read it as zero. It assumes that no comparison with NaN is true.
- `no_nan`: in a block without NaN the comparison alone is enough. `wrong_rule_differs` shows that with a NaN it is not.
- `cut_covers`, `cut_size` and `block_fits`: the blocks of a share hold every row once, and with the patch's number of blocks none is larger than the buffer.
- `no_small_block`: with 32 rows for each thread and at most 1,024 columns, no share of a thread and no block has fewer than 32 rows.
- `num_blocks_fits` and `num_blocks_lost`: the count of the blocks in 32 bits is right up to 2^31 - m rows of a share, for blocks of m rows. Above that it is not positive, so the loop over the blocks does not run. That is the error at the top of this page.

**Not covered**: the compiled code and the C++ source itself, floating-point comparison beyond what `flat_eq_stock` assumes, nodes for categories and for zero
as a missing value, the threads, and what follows the sum. These are only tested. Not covered either is what a compiler does when an `int` overflows: `wrap32` is what x86-64 does.

## Tests

[`tests/lightgbm_predict.py`](../tests/lightgbm_predict.py) compares every byte with the wheel:

- random models made to be awkward: trees with a single leaf, chains of 70 levels, thresholds next to zero, the largest numbers, all three rules for missing values, categories, several
  classes, averages and transformed outputs, with 1 to 1,000 columns,
- random tables with NaN, infinities, subnormal numbers and values next to every rule, in nine forms, with 1 to 400 rows and 1 to 4 threads, and in every form tables that are too narrow or too wide,
- trained models, also with linear trees and DART, and
- on which side of each limit the new code runs, because both sides give the same bits.

Before each call the array for the answers is filled with NaN, so a row that is never written shows. `--defects` plants 30 errors in the C++ code, one at a time, and each must be found. `--own` runs LightGBM's own tests of its Python package on the patched library. `build.sh main` tests the same patch
on LightGBM's main branch at `cb69ca3e`. These are samples, not a proof for all inputs.

**A missing row escaped the first test.** Reusing a buffer can leave the
correct answer in a row that the implementation never wrote. Filling with NaN
makes a missing output visible, but the short defect suite still divided rows
evenly. The [regression](../tests/lightgbm_predict.py) now splits 321 rows
between two threads for a 30-tree model. Dividing before multiplying loses
the final row. The test also exercises sparse inputs wider than the model.

With GCC 14.4.0 on x86-64 the revised test caught all 30 planted defects.
Each of the four local builds matched the release wheel in 13,211 comparisons,
and the path check agreed in 441 calls. These tests leave the [failed timing
decision](#what-the-last-run-measured) unchanged.

In the last run before that no byte differed in 5 times 8,671 results of 240 random and 12 trained models, with the patch on the release at both places in memory, with the patch on main, and in the two builds without it. 4,497 of the 8,671
came from the new code. In 441 more calls it ran exactly where the limits allow it. All 28 errors were found. LightGBM's own tests gave the same
result with the patch and without it: 1,048 passed, none failed.

**LightGBM's tests with small models stall on a busy machine, with either library.** In our first rounds of these tests, `test_pandas_with_numpy_regular_dtypes` took much longer with the patch each time, once for several seconds, and never without. These rounds are not kept. That looked like a fault of the patch, and we stopped until the cause was known:

- 1,194 repeats of the test alone showed no stall, with either library. They lacked the tests that run before it.
- So we ran the suite in its real order up to this test, for both libraries side by side, and counted every parallel region. In 121 rounds each test entered `predict` equally often with both, 924 times in all and always with 2 threads.
- On a quiet machine the test took 0.05 s in all 66 rounds. With other programs running it stalled once in 22 rounds, that time without the patch.
- With a busy program on one of its two CPUs every round stalled, with both libraries, for up to more than a minute.

The lost time is spent waiting for a CPU, almost all of it in training. LightGBM opens about a thousand parallel regions to train a tiny model, and in each one a thread can lose its turn. So we take the four rounds for chance.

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

The method is known. What we add is the measured gain in LightGBM's released code path with the same bits.

- Asadi, Lin and de Vries ([2012](https://arxiv.org/abs/1212.2287)) replaced the branches by index arithmetic and walked several rows at once, to hide the time of memory. That is the closest method.
- QuickScorer (SIGIR 2015), its vector and block forms (2016) and RapidScorer (KDD 2018) keep bit masks of leaves instead of walking. They fit small trees, up to 64 leaves in one word.
- TreeWalker ([2026](https://arxiv.org/abs/2610.03939)) reads LightGBM's models and walks groups of rows through a tree together, if they share the values of some columns. Its authors report the bits of treelite's GTIL when the order of the trees is kept, and compare with production libraries only within a bound for rounding.
- [A study of 2023](https://arxiv.org/abs/2302.04430) notes that LightGBM predicts rows in parallel and without vectorization.

We searched LightGBM's issues and pull requests on 2026-12-23. `PredictRawBatch`, `QuickScorer`, `branchless` and `predict vectorized AVX` had no hits, and `predict SIMD` had one, the pull request for CUDA. The open issues about
speed are [2791](https://github.com/lightgbm-org/LightGBM/issues/2791), [6184](https://github.com/lightgbm-org/LightGBM/issues/6184) (a slow random forest) and
[7326](https://github.com/lightgbm-org/LightGBM/issues/7326) (Python's part of `predict`), and none proposes this. We found no work that compares its bits with those of LightGBM's own `predict`. That does not show that there is none.

## Limits

- One machine (Zen 5), one compiler (GCC 14) and plain x86-64. Times on Arm, with MSVC and with other caches are not measured.
- The new code multiplies no floating-point numbers. It compares, and it adds leaf values in LightGBM's order. So a compiler that fuses products and sums, as on Arm, has nothing to fuse in it. On an Apple M5 with Clang 23.1.5 no byte differed in 3,726 results of nine trained models, with 1 and 4 threads and tables of `float64` and `float32` in both orders. The random models, sparse tables and
  LightGBM's own tests did not run there. LightGBM's build finds OpenMP on a Mac only in Homebrew's folder or on the paths of the compiler.
- At most 8 threads, on one L3 cache.
- [Issue 7438](https://github.com/lightgbm-org/LightGBM/issues/7438) (open): LightGBM does not check the child numbers of a broken model file. The new walk does not check them either.
- A model file with `num_class=3` and one tree for each iteration gets other answers from the patch, as an independent audit found. The new walk places the answers of a row by the trees of an iteration, LightGBM by the classes. LightGBM writes no such file.
- More memory for each thread, where LightGBM keeps one row. For NumPy and pandas tables it is a block of rows, at most 512 kB. For CSR, CSC, Arrow and tables of pointers to rows it is also every pair of column and value in these rows, 16 bytes each.
  In a full table these pairs need more than the block, and in a table that is wider than the model nothing bounds them.
- [Pull request 7431](https://github.com/lightgbm-org/LightGBM/pull/7431) (open) changes the buffers of the old code, next to the lines that this patch changes.
- The patch leaves out the build files of the R package and of Visual Studio, which need the name of the new file. The source of the release does not contain them.
- The patch adds 422 lines and removes 17.
