# Windows in each group in pandas

`groupby(...).rolling` in pandas becomes faster by 1.2 times for a few long groups and by 17 times for many short ones, with the same bits. For the most common use, 500 stocks with five years of days, it is 1.7 times for a mean of 20 days
and only 1.2 times for a window of `"30D"`. These numbers are from screens on one machine, not from official sessions. With 1 to 3 groups almost nothing is gained.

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

**Status: tested, not yet timed in an official session.** The [plan](../benchmarks/pandas-windows-plan.md) is fixed: one thread, one version of pandas.

## What changes

- **Windows of a number of rows, `expanding` and `ewm`**: no loop over groups.
- **Windows of a time**, such as `"30D"`: pandas' own function still runs once for each group, but without an indexer and its arrays. These gain less. Much of their time goes into sorting the times for the index of the result.
- **The test that times rise or fall in each group** compares neighbours in one pass.
- **Several columns** share the bounds.

The old function still runs for a user's own indexer, for a category without rows (it raises an `IndexError` there, which is kept), for missing times, if times both rise and fall in one group, for a window of a narrow integer type such as `int8` or
of more than 2^62 rows, for times of another length than the table, and if times of one group lie so far apart that pandas' own arithmetic wraps (more than 292 years in nanoseconds). So all errors come from the old code.

The compiled loops get the same bounds as before, so every word of the result is the same. In pandas this would be a change of two methods, `GroupByIndexer.get_window_bounds` and
`RollingGroupBy._validate_datetimelike_monotonic`, without new Cython.

## What is proved

[GroupWindows.lean](../AsIf/Optimizations/GroupWindows.lean), from an independent audit, compares the bounds of the new function with those that pandas computes group by group, in int64 arithmetic:

- `new_eq_old`: windows of a number of rows with each `closed`, centered or not, `expanding` and `ewm`, for any sizes of the groups with at most 2^62 rows in all.
- `time_windows`: windows of a time, for all int64 times, also where pandas' arithmetic wraps and it reads outside of its array. There both run the same function, and the theorem does not say that two runs of it agree.
- `same_aggregates`: no window leaves its group, so every function of the rows in a window gives the same.
- `untested_ends_differ` and `memory_matters`: without the test for an end below zero the bounds differ, and cutting the end would not repair it.

Not proved: that pandas raises for windows of 2^63 rows or more, users' indexers, the test that times rise or fall, what is kept between columns, the compiled loops over the windows, and that NumPy and pandas do what the definitions in the file say.

## Tests

`tests/pandas_windows.py` runs random calls with pandas as installed and with the new functions in one process, and compares everything a caller can see: bytes of the values, types, codes and levels of the index, names, columns, `attrs`,
flags, warnings with their lines, and exceptions with their text and cause. The calls mix one and two keys, categories with and without rows, missing keys, `sort`, `dropna`, `observed`, `as_index`, levels,
equal labels, windows of rows and times, `min_periods`, `center`, `closed`, `on`, time zones and units, missing and falling times, times 300 years apart, users' indexers, and 24 ways to end the call. One of these asks the same indexer twice, with
another `min_periods`. `--defects` plants 29 errors, one at a time, and each must be found.

These are samples. The [proof](#what-is-proved) covers the bounds for all inputs, but not the Python and Cython text. An independent audit found five calls that an earlier form of this test had missed. Times 300 years apart and a window of type `int8` gave other answers. A huge centered window and too few times, with windows of a time and with windows of rows, gave an error of another type or none.
All five are repaired and in the test now.

**pandas itself goes wrong there.** When the difference of two times wraps, its loop can set an end of -1, and for the next row it reads the element before its array, because the file is compiled without bounds checks. We keep what pandas returns.

## On Arm, a screen

One run on an Apple M5 Pro on 2026-12-23 with the same pandas, three tables for each call, five pairs, not archived.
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

- With few large groups nearly all time goes into the loop over the windows, and nothing is gained.
- Rows that are not in group order, for example sorted by date, gain less than the same rows in group order. The largest part of what remains there is the index of the result: pandas hashes and sorts the row labels to build it.
  Numbering the groups and taking the rows into group order come next. `pandas_windows.py --today` prints the shares.
- The new functions are put in place of two methods from outside. A patch of pandas would not need the counters that the tests use.
- One machine and one version of pandas, and [a screen on Arm](#on-arm-a-screen).
