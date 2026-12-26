# Correlation of all pairs of columns in pandas

[Functions](../benchmarks/pandas/shared_corr.pyx) ·
[Proof](../AsIf/Optimizations/SharedCorr.lean), [its words](../AsIf/Optimizations/SharedCorrWords.lean) ·
[Tests](../tests/pandas_corr.py) ·
[Plan](../benchmarks/pandas-corr-plan.md)

`DataFrame.corr()` takes one pair of columns at a time. For every row that both columns
have, it updates two means, two sums of squares and a sum of products:

```c
dx = x - mx;  dy = y - my;
mx += 1.0 / n * dx;  my += 1.0 / n * dy;
sxx += (x - mx) * dx;  syy += (y - my) * dy;  sxy += (x - mx) * dy;
```

Each of the five values depends on itself one row earlier, so a CPU cannot start the next
row early, and a compiler may not reorder the sums. But the pairs do not depend on each
other. The new functions run many pairs side by side. Each pair keeps its operations and
the order of its rows. On the tested build the sampled outputs agreed
even on NaN bits. Matching operation order alone cannot guarantee
that another compiler will fuse the same products.

**Status: measured in two sessions.** `corr()` of 100 columns and 2,520 rows is 16 to 22 times as fast as in pandas 3.1.2 if all columns
miss the first row, and 1.95 to 1.98 times if 1% is missing at random. Spearman of 100 columns and 252 rows with 1% missing is 35 to 42 times
as fast. Pearson gains nothing below 16 columns. [Results](#results)

**A selected shape loses.** The original sessions omitted tables with
many columns populated only in the last rows, such as new stocks,
standing before the full columns. Pearson has 0.70 to 0.89 times
the speed of pandas there. [An independent audit](#a-shape-that-loses) found it afterwards, and two more sessions measured it. So the Pearson part is not ready for pandas in this form. Spearman gained in most shapes that the audit tried. In tables of 20,000 x 20 whose columns are nearly empty it gained nothing, and in some runs it lost a few percent.

## Three cases

**Columns that miss the same rows.** The mean and the sum of squares of a column depend on
the other column only through the rows that both have. So columns with the same missing rows
need one chain per column and only one sum per pair. This covers tables without missing
values, `df.pct_change()`, which misses the first row everywhere, and columns that start on
the same date. Two such groups share their common rows, so they work in the same way. In
Pearson, fewer than four such columns are treated like columns with gaps of their own.

**Columns with gaps of their own.** All five chains belong to the pair. Up to 32 pairs of one
column run side by side. In a row that one of the columns misses, both distances are
multiplied by zero, and the lane adds zeros to its state. That changes nothing while the
state is finite. A state that is not finite never becomes finite again, so one test at the
end finds these pairs, and the old loop computes them. Fewer than 8 pairs also use the old loop.

**Spearman.** pandas sorts both columns again for every pair with different missing rows.
But leaving out rows does not change the order of the others. So one sort per column is
enough, and one pass over it ranks the common rows. Average ranks are multiples of one half and
exact, so any way to compute them gives the same words.

**Where Pearson keeps the old loop.** Fewer than 16 columns, or below 65,536 rows times pairs. One comparison of sizes
decides. The new functions are a module of their own, and pandas' module `algos` stays as it is, byte for byte. So small tables
run the same machine code as before. In pandas this would be one new module, and `DataFrame.corr` and `cov` would call it.
In screens the speed of the old loop seemed to depend on where it lies in its module. The sessions time it in two places and
do not show that: over 11 tables the second place is as fast as the first or very slightly faster, and in no table do both sessions agree.
[The plan](../benchmarks/pandas-corr-plan.md#what-the-screens-changed) tells how that was found.

**Left on the table.** These gained in screens and are left out:

- Fewer than 16 columns that all miss the same rows, as after `pct_change()`. Finding out whether they do costs time
  in every table where they do not.
- 4 to 15 columns without a missing value. The pull request below covers them in another way.

## What is proved

The order lemmas use common operations on each side. The [binary64
result](../AsIf/Optimizations/SharedCorrWords.lean) for masked
Pearson lanes requires nearest-even rounding, separate multiplication
and addition, and a retained finite state. Nonfinite lanes fall back.

- `run_eq_columns`: over the same rows the loop splits into one chain per column and one sum
  per pair.
- `cross_blocks`: the sums may take the rows in blocks, all pairs block by block.
- `runMasked_eq_run`: skipping rows equals collecting the others first.
- `lane_eq_runMasked`: a lane that multiplies by one or zero and ends finite holds the state
  of the loop over one pair. This assumes eight facts about zeros and finite values.
- `zeros`: the eight facts hold for the binary64 words of `AsIf/Float64`, which round to nearest and do not fuse.
- `lane_words`: so for all words and any missing values, a lane that the code keeps has the words of the loop
  over one pair. Here the lane is written as the code runs it: it leaves out the rows that `x` misses, and `y` is zero where it misses.

The proof does not cover the compiled code, fused operations, the grouping, the quotient or Spearman.

## Tests

`tests/pandas_corr.py` compiles the new functions alone and compares every byte with the
wheel's functions: random tables, tables made for Spearman (ties, infinities), and every small shape with
every fill and `min_periods`, through `DataFrame.corr` and `cov`. It does so once with the normal
limits and once with limits that send small tables through every path. Next to each limit it also tests which
function runs, because both give the same words. Spearman sorts NaN as infinity, so every pair of columns with
four values out of NaN, both infinities, 1 and 2 is compared as well. `--defects` plants 22
errors, one at a time, among them limits that are off by one, and each must be found. The benchmark driver compares every output again.

These are samples, not a proof for all inputs.

## Results

Two sessions of the [plan](../benchmarks/pandas-corr-plan.md), which was fixed first, on CPU 11 and CPU 14 of a Ryzen 9 9950X at
`f6c685e41efb4fd77033f2bd055688d1d7d19781`, one thread. The [reader](../benchmarks/pandas_corr_evidence.py) replays them from the archives, and `--show` prints every comparison.
A range covers the medians of all twelve runs: three seeds, two places, two sessions. The host rejected 4 of the 64 parts that ran.

| Primary comparison | pandas 3.1.2 | New | Times as fast | Lowest 95% bound |
|---|---:|---:|---:|---:|
| `corr`, 2,520 x 100, missing: first row | 23.78 ms | 1.30 ms | 16 to 22 | 15.92 |
| `corr`, 2,520 x 100, missing: 1% | 23.39 ms | 11.91 ms | 1.95 to 1.98 | 1.95 |
| `spearman`, 252 x 100, missing: 1% | 87.37 ms | 2.30 ms | 35 to 42 | 34.51 |

The plan asked for a bound above 1.5.

**`corr()`: times as fast as the wheel, by missing values.** Sizes that keep the old loop are controls and not shown.

| Rows x columns | none | first row | every 20th column | five start dates | own start date | 1% | 20% |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2,520 x 100 | 16 to 22 | 16 to 22 | 8.4 to 9.5 | 11 to 12 | 1.82 to 1.87 | 1.95 to 1.98 | 2.6 to 2.7 |
| 10,000 x 100 |  | 16 to 22 |  |  | 1.81 to 1.84 | 1.94 to 1.98 |  |
| 504 x 500 |  | 17 to 22 |  |  | 1.14 to 1.24 |  |  |
| 100,000 x 20 | 9.6 to 11 | 9.4 to 11 |  |  | 1.48 to 1.52 | 1.60 to 1.63 |  |
| 500 x 16 |  | 5.0 to 5.2 |  |  | 1.20 to 1.24 | 1.30 to 1.32 |  |
| 300 x 30 | 8.9 to 10 | 7.5 to 8.4 | 4.6 to 4.9 | 2.3 to 3.1 | 1.56 to 1.61 | 1.68 to 1.70 | 2.3 to 2.4 |
| 20 x 200 | 7.1 to 8.1 | 5.6 to 6.2 | 5.2 to 6.1 | 4.4 to 5.3 | 3.8 to 4.0 | 2.5 to 3.0 | 1.76 to 2.1 |

`cov()` at 2,520 x 100: first row 16 to 21, own start date 1.80 to 1.86, 1% 1.94 to 1.97. Without missing values pandas calls `np.cov`, and nothing changes.

**`corr(method="spearman")`: times as fast as the wheel, by missing values**

| Rows x columns | none | first row | every 20th column | five start dates | own start date | 1% | 20% |
|---|---:|---:|---:|---:|---:|---:|---:|
| 10,000 x 1 | 3.4 to 3.6 | 3.8 to 4.0 |  |  |  | 3.8 to 3.9 |  |
| 10,000 x 2 | 3.5 to 3.6 | 3.3 to 3.4 |  |  |  | 6.9 to 7.2 |  |
| 10,000 x 3 | 3.8 to 3.9 | 3.7 to 3.8 |  |  |  | 9.9 to 10 |  |
| 10,000 x 4 | 3.9 to 4.0 | 3.8 to 4.0 |  |  |  | 12 to 13 |  |
| 252 x 100 | 5.1 to 5.9 | 7.3 to 8.4 | 22 to 25 | 136 to 160 | 29 to 31 | 35 to 42 | 35 to 39 |
| 3 x 3 | 1.76 to 1.81 | 1.60 to 1.66 | 2.9 to 3.0 | 1.77 to 1.83 | 1.76 to 1.84 | 2.9 to 3.0 | 2.9 to 3.0 |
| 10 x 5 | 2.4 to 2.5 | 2.2 to 2.3 | 4.7 to 5.0 | 4.8 to 7.5 | 6.6 to 8.2 | 4.7 to 5.0 | 8.5 to 9.0 |
| 30 x 5 | 2.3 to 2.4 | 2.1 to 2.2 | 4.6 to 4.8 | 6.3 to 6.7 | 7.7 to 8.4 | 4.5 to 8.5 | 8.1 to 8.5 |
| 100 x 10 | 3.2 to 3.3 | 2.5 to 2.6 | 6.0 to 6.3 | 13 to 16 | 18 to 19 | 18 to 19 | 18 to 19 |
| 300 x 30 | 4.0 to 4.1 | 4.4 to 4.6 | 12 | 38 to 42 | 20 to 23 | 25 to 30 | 25 to 27 |
| 1,000 x 10 | 3.2 to 3.4 | 3.4 | 6.5 to 6.8 | 9.2 to 12 | 12 to 14 | 16 to 18 | 14 to 15 |
| 20 x 200 | 7.4 to 8.3 | 8.2 to 8.9 | 18 to 39 | 678 to 818 | 773 to 829 | 221 to 282 | 163 to 182 |

**The compiler is not the gain.** Against `again`, the same source built here: `corr-2520x100-first` 16 to 22; `spearman-252x100-first` 6.8 to 7.9; `corr-2520x100-gaps1` 1.96 to 1.98; `spearman-252x100-gaps1` 35 to 43.

**The cost for small tables** is one comparison of sizes. Against `again`, the median difference is below 1% of the call for 10 x 2, and smaller still for 300 x 10. Not all runs of 300 x 10 show it.

**Losses in the sessions.** One of the 194 comparisons has a run below 0.95. None blocks. The sessions did not contain [the shape that loses](#a-shape-that-loses).

- **Controls, 1.** No new function runs there:
  - `corr-1000x10-gaps20` against `stock`: 1 of 12 runs, lowest 0.947
- The slowest run of a control against `again` has 0.988, `corr-10x2-none`: the same function of the same file, so this is the noise and one comparison of sizes.
- The slowest run of a control against `stock` has 0.947, `corr-1000x10-gaps20`: this is the build.

## A shape that loses

An independent audit found this after the sessions. The first short column of the table has values only in the last 2% of the rows, each further one in one row more (up to 7.4% at 500 x 40),
and each of the other columns misses one row. The results are equal. The time is not. [Two sessions of their own](../benchmarks/audit-losses-plan.md) measured Pearson on twelve such tables, held one column after the other, and
[their reader](../benchmarks/audit_losses_evidence.py) prints every number. The shapes were chosen because the audit saw a loss there or beside them. So the table says how large the loss is, and not how often such tables occur.
Each range is that of the medians of twelve runs, as times the speed without the patch. A shape **loses** if two of the six runs of a session have a median below 0.95. The bold ranges do, in both sessions.

| Rows x columns | Short columns | Against pandas 3.1.2 | Against the same source built here |
|---|---|---|---|
| 2,520 x 20 | first 17 | **0.70 to 0.74** | **0.73 to 0.74** |
| 2,520 x 20 | first 14 | **0.76 to 0.77** | **0.76 to 0.77** |
| 2,520 x 20 | 14 in random places | **0.83 to 1.00** | **0.82 to 1.00** |
| 2,520 x 20 | last 14 | 0.98 to 1.09 | 0.98 to 1.00 |
| 500 x 40 | first 28 | **0.81 to 0.85** | **0.83 to 0.85** |
| 500 x 40 | 28 in random places | 0.99 to 1.14 | 1.01 to 1.14 |
| 2,520 x 50 | first 35 | **0.82 to 0.86** | **0.80 to 0.86** |
| 2,520 x 100 | first 70 | **0.84 to 0.89** | **0.87 to 0.89** |
| 2,520 x 100 | last 70 | 1.66 to 1.85 | 1.67 to 1.86 |
| 20,000 x 40 | first 28 | **0.75 to 0.79** | **0.78 to 0.80** |
| 20,000 x 40 | 28 in random places | 0.99 to 1.15 | 0.97 to 1.14 |
| 100,000 x 20 | first 14 | **0.74 to 0.77** | **0.73 to 0.77** |

A call goes from 0.18 to 0.25 ms in the first of these tables and from about 10 to about 13 ms in the last. With 14 short columns in random places the seed decides: at two of three seeds the range is 0.82 to 0.85, at the third 0.99 to 1.00.
Short columns at the end do not lose, and 70 of 100 gain. The host rejected 11 parts, which ran again. The patched module is a second build of the same source, because the first is gone. Its functions have the same names, addresses and sizes as in the first sessions.

The rest comes from the audit's runs on a shared host. They are screens, not evidence, and their logs are not archived here. In row order the new functions lost against the wheel in most of the same tables. With 90% of the values missing at random, tables from 500 x 40 on gained and 5 x 200 did not.
Spearman with short columns first gained in every such table, but less at 20,000 x 20 than up to 2,520 rows, and there least with 19 short columns.

The source explains it. `corr_lanes` leaves a row only if the column x has no value there. If x is full and the columns y beside it are nearly empty, all lanes compute in every row, while the old loop leaves the row as soon as one of the two is missing.
There is no repair yet.

## On Arm, a screen

One run on an Apple M5 Pro on 2026-12-23, on a host that was not quiet and that nothing checked. So this is not evidence. [The output](../benchmarks/evidence/arm-screens.json) is kept. Both the old and the new functions were compiled there by Apple's Clang 21.0.0 with `-O3`, and
three tables of each shape were timed in five pairs. Clang fuses `a * b + c` there into one operation with one rounding, which plain x86-64 does not have. GCC in the mode that pandas uses does not: `nancorr` of pandas 3.1.2 holds fused operations in the macOS wheel for Arm and none in the Linux wheel for Arm.

| Table | Pearson | Spearman |
|---|---|---|
| 1,000 x 100, no missing values | 18.8 to 18.9 | 2.3 to 2.4 |
| 1,000 x 100, one value in 100 missing | 1.16 | 38.0 to 38.4 |
| 1,000 x 100, one row in 10 missing | 17.8 to 17.9 | 3.2 to 3.4 |
| 10,000 x 50, one value in 100 missing | 1.17 to 1.18 | 33.6 to 33.8 |
| Tables of up to 1,000 x 15 | 0.98 to 1.01 | 1.7 to 24.0 |

The lowest median of all 63 shapes was 0.98. **Results:** the test of this study found no difference in Spearman. Its sums of ranks are exact up to about 300,000 rows, and fusing cannot change them there. In Pearson
A few of the random tables differed, and those that we looked at more closely only in the sign of zeros. With fusing turned off none differed.

## Limits

- [pandas PR 71928](https://github.com/pandas-dev/pandas/pull/71928) (open) sends tables **without** missing
  values through a matrix product, for Pearson and Spearman. That is faster still, and gives other words on purpose: it
  shows that the present Pearson results are wrong for some finite data, such as `x + 1e15`, `x * 1e160` and nearly constant
  columns. It leaves tables with a missing value on the old loops. So the lasting use of this study is
  tables with missing values. There it keeps those wrong results too.
- NaN bits and the results for infinities are those of the old functions on this compiler and machine.
- One machine (Zen 5) and one compiler (GCC 14, SSE2). Other vector widths are not measured, and for Arm there is only
  [a screen](#on-arm-a-screen). The wheel comes from another GCC 14, so the plan compares with the wheel and with its source built here.
- In Pearson, fewer than 16 columns gain nothing.
- More memory. Pearson needs at most one more table of the size of the result, about 3 kB per column and 8 bytes
  per row. Spearman keeps the order of every column, two tables of ranks
  and, with missing values, a filled copy. An independent audit found its peak, and [`memory_peaks.py`](../benchmarks/memory_peaks.py) [counts it](../benchmarks/evidence/memory-peaks.json) beyond the result, in tables of the size of the input: 4.39 against 1.17 in pandas
  for 20,000 rows and 200 columns with 1% missing, 3.0 more than pandas for 200,000 x 30, and 2.2 more without missing values. That is the memory asked for. With 1% missing a process
  grows by about one table less, because one work array is then hardly touched. The audit saw that, and it is not archived.
- The functions hold the state of up to 32 pairs per column, so the code is longer than the loop that it replaces.
- **Single slow runs, cause unknown.** In a retest before the sessions a few runs on tables with start dates took about twice the usual time. They were too few to tell the builds apart. They do not move the medians here. Counters for them were planned and never measured.
