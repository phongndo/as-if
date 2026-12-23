# Correlation of all pairs of columns in pandas

[Functions](../benchmarks/pandas/shared_corr.pyx) ·
[Proof](../AsIf/Optimizations/SharedCorr.lean) ·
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
the order of its rows, so every word of the result stays the same, NaN bits included.

**Status: the plan is written, and no official session has run yet.** Screens on one machine, which are not
evidence, had 100 or more columns and 1,000 or more rows. When most columns miss the same rows, `corr()`
was 9 to 24 times faster. When every column has gaps of its own, it was 1.6 to 3.0 times faster, and Spearman was
26 to 37 times faster.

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
That matters because the speed of the old loop depends on where it lies in its module.
[The plan](../benchmarks/pandas-corr-plan.md#what-the-screens-changed) tells how that was found.

**Left on the table.** These gained in screens and are left out:

- Fewer than 16 columns that all miss the same rows, as after `pct_change()`: 1.4 to 3.8 times. Finding out whether they do costs time
  in every table where they do not.
- 4 to 15 columns without a missing value: up to about 4 times. The pull request below covers them in another way.

## What is proved

For any rounding and with overflow:

- `run_eq_columns`: over the same rows the loop splits into one chain per column and one sum
  per pair.
- `cross_blocks`: the sums may take the rows in blocks, all pairs block by block.
- `runMasked_eq_run`: skipping rows equals collecting the others first.
- `lane_eq_runMasked`: a lane that multiplies by one or zero and ends finite holds the state
  of the loop over one pair. This assumes eight facts about zeros and finite values. They hold
  in IEEE formats that round to nearest, but **they are hypotheses here, not theorems**.

The proof does not cover the compiled code, the grouping, the quotient or Spearman.

## Tests

`tests/pandas_corr.py` compiles the new functions alone and compares every byte with the
wheel's functions: random tables, tables made for Spearman (ties, infinities), and every small shape with
every fill and `min_periods`, through `DataFrame.corr` and `cov`. It does so once with the normal
limits and once with limits that send small tables through every path. Next to each limit it also tests which
function runs, because both give the same words. Spearman sorts NaN as infinity, so every pair of columns with
four values out of NaN, both infinities, 1 and 2 is compared as well. `--defects` plants 22
errors, one at a time, among them limits that are off by one, and each must be found. The benchmark driver compares every output again.

These are samples, not a proof for all inputs.

## Limits

- [pandas PR 71928](https://github.com/pandas-dev/pandas/pull/71928) (open) sends tables **without** missing
  values through a matrix product, for Pearson and Spearman. That is faster still, and gives other words on purpose: it
  shows that the present Pearson results are wrong for some finite data, such as `x + 1e15`, `x * 1e160` and nearly constant
  columns. It leaves tables with a missing value on the old loops. So the lasting use of this study is
  tables with missing values. There it keeps those wrong results too.
- NaN bits and the results for infinities are those of the old functions on this compiler and machine.
- One machine (Zen 5) and one compiler (GCC 14, SSE2). Other vector widths and Arm are not measured. The wheel comes from
  another GCC 14, so the plan compares with the wheel and with its source built here.
- In Pearson, fewer than 16 columns gain nothing.
- More memory. Pearson needs at most one more table of the size of the result, about 3 kB per column and 8 bytes
  per row. Spearman keeps the order of every column and a second table of ranks, two more tables of the size of the input.
- The functions hold the state of up to 32 pairs per column, so the code is longer than the loop that it replaces.

