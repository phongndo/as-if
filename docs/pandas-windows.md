# Windows in each group in pandas

For fixed row counts, `groupby(...).rolling` in pandas can find the
bounds for all groups at once. Time windows still call the pandas
bounds function once per group. For 10,000 groups of about 10 rows a
four-row mean became 14.8 to 15.8 times as fast. For 500 stocks with
five years of days, the accepted version reached 1.62 to 1.72 times
the speed of pandas for one column. The `"30D"` window on that
table reached 1.09 to 1.10 in the accepted version and 0.93 to 1.08
in the earlier version.

**Accepted by its [plan](../benchmarks/pandas-windows-plan.md) at the second attempt.** The plan refused the first version, because that window on that table was slower than pandas in two of six runs of one session, 0.93 and 0.94 of its speed. A leaner version got
[one last attempt](../benchmarks/pandas-windows-plan.md#the-refusal-and-a-last-attempt), with the reason and the rule written down before it ran. It passed, in two sessions on 2026-12-23 at revision `9e28b362`. That does not show that the change repaired the loss: the refused version could have passed a second try as well.
So the table gives both. One machine, one thread, nothing sent to pandas.

[Functions](../benchmarks/pandas/grouped_windows.py) ·
[Tests](../tests/pandas_windows.py) ·
[Plan](../benchmarks/pandas-windows-plan.md)

`df.groupby("store")["sales"].rolling(4).mean()` first finds out, for every row, where its window starts and ends. pandas 3.1.2 does that in a Python loop:
for each group it creates an indexer object and about ten small arrays. With several columns it does all of it again for each. The loop over the windows, in Cython, then runs once per column over all
groups. With many small groups most of the time goes into the bounds.

But the windows of a group are those of one long column, moved by the start of the group and cut at its edges. So a few operations on whole arrays give the bounds of all groups:

```python
end = np.arange(1, rows + 1)
start = np.maximum(end - window, np.repeat(starts, sizes))
```

**What the sessions measured**, 972 runs of 30 paired blocks in 81 comparisons for the accepted version and 960 in 80 for the refused one, equal bytes in every pair. One part was repeated for the accepted version and five for the refused one, because the host was busy. Lowest and highest median of the runs, in parentheses those of the refused version. Above 1 the new functions are faster.

| Groups and rows | pandas 3.1.2, mean of one column, average of 12 medians | New, the same | One column | Three columns | 30 days |
|---|---:|---:|---:|---:|---:|
| 500 stocks, 5 years of days | 12.34 ms | 7.31 ms | 1.62 to 1.72 (1.10 to 1.78) | 1.83 to 1.90 (1.09 to 2.41) | 1.09 to 1.10 (**0.93 to 1.08**) |
| 500 stocks, a year of days | 5.31 ms | 1.52 ms | 3.40 to 3.53 (3.42 to 3.55) | 4.42 to 4.59 (4.43 to 4.61) | 1.38 to 1.42 (1.34 to 1.48) |
| 3,331 series of 143 weeks | 32.41 ms | 7.49 ms | 3.89 to 4.79 (4.64 to 4.71) | – | 1.51 to 1.55 (1.52 to 1.55) |
| 1,000 groups of 10 rows | 7.19 ms | 0.59 ms | 12.03 to 12.27 (12.00 to 12.25) | 21.80 to 22.30 (21.87 to 22.32) | 3.19 to 3.32 (4.02 to 4.19) |
| 10,000 customers, about 10 rows | 71.73 ms | 4.68 ms | 14.76 to 15.79 (14.79 to 15.65) | – | – |
| 10 groups of 1,000 rows | 0.34 ms | 0.25 ms | 1.36 to 1.37 (1.36 to 1.37) | 1.45 to 1.47 (1.45 to 1.47) | 1.07 to 1.08 (1.07 to 1.08) |
| 10 groups of 20,000 rows | 3.15 ms | 2.62 ms | 1.14 to 1.28 (1.17 to 1.46) | – | 1.01 to 1.05 (1.03 to 1.04) |
| 3 groups of 20 rows | 0.17 ms | 0.15 ms | 1.14 to 1.14 (1.14 to 1.14) | 1.17 to 1.18 (1.17 to 1.18) | 1.01 to 1.03 (1.02 to 1.04) |

No run of the accepted version was below 0.95; the lowest was 0.977, for one group of 5 rows. pandas against itself on the table that had blocked gave 0.995 to 1.003.
**The leaner version costs something**: with a window of 30 days, 1,000 groups of 10 rows gain 3.2 to 3.3 times instead of 4.0 to 4.2. The likely reason is that the bounds are now written group by group; we did not check it.

With times in the table index, the [four-row mean](../benchmarks/pandas_windows_cells.py)
gained 6.7 to 6.9 times for 1,000 groups of 10 rows and 6.9 to 7.5
for 10,000 groups of about 10 rows across all four sessions. Both
functions then spend more time on the index of the result. The
[driver](../benchmarks/pandas_windows.py) uses `on` for the 30-day window.
`python3 -B benchmarks/pandas_windows_evidence.py` replays both verdicts
and `--show` prints every comparison.

## What changes

- **Windows of a number of rows, `expanding` and `ewm`**: no loop over groups.
- **Windows of a time**, such as `"30D"`: pandas' own function still runs once for each group, but without an indexer and its arrays. These gain less. Much of their time goes into sorting the times for the index of the result.
- **The test that times rise or fall in each group** compares neighbours in one pass.
- **Several columns** share the bounds.

The old function still runs for a user's own indexer, for a category without rows (it raises an `IndexError` there, which is kept), for missing times, if times both rise and fall in one group, for a window of a narrow integer type such as `int8` or
of more than 2^62 rows and for times of another length than the table.
For time windows the [implementation](../benchmarks/pandas/grouped_windows.py)
falls back if a computed end precedes its group's start. It detects
this after calling the pandas loop, so the check cannot prevent an
earlier outside read.

The measured calls matched the old result bytes. In pandas this would be a change of two methods, `GroupByIndexer.get_window_bounds` and
`RollingGroupBy._validate_datetimelike_monotonic`, without new Cython.

## What is proved

[GroupWindows.lean](../AsIf/Optimizations/GroupWindows.lean), from an independent audit, compares the bounds of the new function with those that pandas computes group by group, in int64 arithmetic:

- `new_eq_old` covers nonnegative row windows for each `closed` and
  centering choice, `expanding` and `ewm`, with at most 2^62 rows in all.
- `time_windows` covers int64 times with at most 2^62 rows in total.
  With a negative end both sides use the same fallback and the same
  modeled memory. In `memory_matters` changing the word before the
  array changes the ends from `[0, −1, 2]` to `[0, −1, −2]`.
  Independent executions may therefore disagree.
- `moved_test`: the new function looks for such a table after it has moved the ends, for an end below the start of its group. That finds the same tables as an end below zero before.
- `same_aggregates` applies to the row windows satisfying `Kind.Fits`.
  No such window leaves its group.
- `untested_ends_differ` and `memory_matters`: without the test for an end below zero the bounds differ, and cutting the end would not repair it.

What is proved is a model, written by reading the Python of `grouped_windows.py` and pandas 3.1.2. No machine code and no Python is verified, and whole calls are compared with pandas on samples only.

Not proved: that pandas raises for windows of 2^63 rows or more, users' indexers, the test that times rise or fall, what is kept between columns, the compiled loops over the windows, that `np.minimum.reduceat` gives the smallest end of each group, and that NumPy and pandas do what the definitions in the file say.

## Tests

`tests/pandas_windows.py` runs random calls with pandas as installed and with the new functions in one process, and compares everything a caller can see: bytes of the values, types, codes and levels of the index, names, columns, `attrs`,
flags, warnings with their lines, and exceptions with their text and cause. The calls mix one and two keys, categories with and without rows, missing keys, `sort`, `dropna`, `observed`, `as_index`, levels,
equal labels, windows of rows and times, `min_periods`, `center`, `closed`, `on`, time zones and units, missing and falling times, times 300 years apart, users' indexers, and 24 ways to end the call. One of these asks the same indexer twice, with
another `min_periods`. `--defects` plants 32 errors, one at a time, and each must be found.

These are samples. The [proof](#what-is-proved) concerns modeled
bounds under its size and memory assumptions. An independent audit found five calls that an earlier form of this test had missed. Times 300 years apart and a window of type `int8` gave other answers. A huge centered window and too few times, with windows of a time and with windows of rows, gave an error of another type or none.
All five are repaired and in the test now.

**pandas itself goes wrong there.** When the difference of two times wraps, its loop can set an end of -1, and for the next row it reads the element before its array, because the file is compiled without bounds checks.
So its own answer depends on what lies there. For 6 rows, some in 1721 and some in 2021, the ends of a window of `"5D"` were 0, -1, 2, 3, 4, 5 with a zero before the array, and 0, -1, -2, -3, -4, -5 with a large number.
The new functions leave such a table to pandas, and get its answer or another of its answers. On a Mac one call of the test differed in many runs and not in the others for that reason. Now the test puts the same value before every array for both sides, and changes it from call to call.

## On Arm, a screen

One run on an Apple M5 Pro on 2026-12-23 with the same pandas, three tables for each call, five pairs. The host was not quiet and nothing checked it.
[The output](../benchmarks/evidence/arm-screens.json) is kept.
These times are from before the [repair](#tests). The test above ran there on the repaired functions with 20,000 random calls and found no difference.

| Call | Speed over pandas |
|---|---|
| Mean of 4 values, 1,000 groups of 10 rows, one column and three | 12.4, 24.4 to 24.6 |
| Mean of 4 values, 3,331 groups of 143 rows | 4.4 to 4.5 |
| Mean of 4 values, 500 groups of 252 rows, one column and three | 3.1, 4.8 |
| Sum over 30 days, 500 groups of 252 rows | 1.4 |
| `expanding`, `ewm`, 500 groups of 252 rows | 2.0, 1.7 |
| One group of 5 rows | 1.00 to 1.08 |

The lowest median of all 76 comparisons was 0.99.

## Limits

- With few large groups gains depend on the window. The accepted
  version on 10 groups of 1,000 rows reached 1.36 to 1.37 times the
  speed of pandas for the four-row mean and 1.07 to 1.08 for the
  30-day window.
- Rows that are not in group order, for example sorted by date, gain less than the same rows in group order. The largest part of what remains there is the index of the result: pandas hashes and sorts the row labels to build it.
  Numbering the groups and taking the rows into group order come next. `pandas_windows.py --today` prints the shares.
- **Not timed**: `center=True`, a window of a time on the index of the table instead of `on`, two keys, and a user's own indexer on a large table.
- A window of a time on a `PeriodIndex` always takes the old function, because pandas makes that window a float. The answers are the same and nothing is gained.
- The bounds that the indexer returns are the arrays that it keeps for the next column. pandas does not write to them, by reading. Someone who calls a `GroupByIndexer` by hand and changes its result also changes its next answer. The old function makes new arrays each time.
- The same person can hand it `groupby_indices` that pandas never makes, with positions far below zero, NaN or objects. There some calls of an independent audit differed.
- The new functions are put in place of two methods from outside. A patch of pandas would not need the counters that the tests use.
- One machine and one version of pandas, and [a screen on Arm](#on-arm-a-screen).
