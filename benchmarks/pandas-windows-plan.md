# Windows in each group in pandas: plan

Written on 2026-12-23, before the runs. Exploratory screens on the same machine guided it and are not evidence.
[What they changed](#what-the-screens-changed) is at the end, and [a repair after the first session](#a-repair-after-the-first-session).

**Question.** For `groupby(...).rolling`, `expanding` and `ewm` pandas finds the bounds of the windows in a Python loop over the groups, and again for every column.
[`grouped_windows.py`](pandas/grouped_windows.py) finds the bounds of all groups with a few operations on whole arrays, once for all columns. How much time does that save?

## Arms

| Arm | What runs |
|---|---|
| `stock` | pandas 3.1.2 from its wheel |
| `pass` | the same, with two methods replaced by those of `grouped_windows.py` |
| `repeat` | `pass` again, in other processes |

Nothing is compiled. Both arms run the same compiled loops over the windows, from the wheel, so there are no two places of a loop to compare. `repeat` takes the place of the
second placement in the other plans: where objects lie in memory differs from process to process. The driver records the SHA-256 of the new file and of the four files of pandas that take part.
`core/indexers/objects.py` of the release equals that of pandas' main at `9670b9a7a8fd`, and so does the function that this work replaces there.

**What people write instead.** `transform(lambda s: s.rolling(4).mean())` and a pivot to one column per group give the same words. The first is slower than `stock` in screens, the second as well for most shapes. The column and three shifts of it, divided
by 4, are faster than `stock`, but give other words, and exist only for sums and means. None of them is an arm. `pandas_windows.py --today` times them, and the study reports that as a screen.

## Workloads

Seven calls: the mean of 4 rows for one and for three columns, the standard deviation of the 4 rows before with `min_periods=1`, the maximum of 4 rows, the sum of 30 days, and `expanding` and `ewm` means.
Thirteen tables from 1 group of 5 rows to 10,000 groups of about 10 rows.

The gain depends on the shape: it is large for many small groups and small for few large ones. So the study leads with the spread, and not with the best case. Large tables have few calls. Small ones, where a loss would show first, have all seven.

| Shape | Where it comes from |
|---|---|
| 500 x 1,260 and 500 x 252 | Five years and one year of trading days of 500 stocks. The most common key: a search of public Python code on 2026-12-23 for files with `.rolling(` found 11,200 that group by `symbol` or `ticker`, 1,160 by `team`, 787 by `player_id`, 635 by `customer_id` or `user_id`, and 565 by a store |
| 3,331 x 143 | Weekly sales by store and department in the Walmart competition. Named as the typical shape after rough profiles and before the kill test, and before the search above |
| 1,000 x 10 | pandas' own benchmark, `asv_bench/benchmarks/rolling.py` |
| 10,000 x about 10 | Orders by customer |
| 10 x 1,000, 3 x 20 and smaller | Few groups, where little can be gained |

[`pandas_windows_cells.py`](pandas_windows_cells.py) lists them, and these besides: rows in random order or by date, names or categories as keys, times that fall, and tables whose index holds the times.

- **Nothing to gain**: a user's own indexer, for which the old function still runs after a test.
- **Controls**: `rolling` without groups. No new function runs there, and the driver checks that. It also checks for every other comparison whether the new or the old function ran.

## Protocol

[Paired blocks](README.md), 30 per comparison, three seeds, byte equality of values and index, sessions on CPU 11 and then CPU 14 at one revision. One thread. A session runs in 10 [parts](parts.py)
of at most 28 seconds. A part is repeated only if the driver rejects it for its host, and the archive lists each such rejection.

## Decisions

A run is one comparison with one seed, arm and session, so a comparison has 12 runs.

- **Primary**: the mean of 4 rows of one column at 3,331 x 143 and at 10,000 groups of about 10 rows. A gain counts if the 95% interval of all 12 runs lies above 3. Each is judged alone.
- 500 x 1,260, the most common shape, is no primary comparison, because its gain is known to be small. The study states it first all the same.
- This study has its own files, archives and verdict, and depends on no other work on pandas.
- **A loss** is a median ratio below 0.95. A comparison blocks if at least two of the six runs of one session lose. One such run alone is listed as an accident. Losses in controls are listed and do not block.
- One machine and one thread. Nothing is claimed for other CPUs.

## What the screens changed

1. **The upper edge.** The first version cut every window at both edges of its group. A window that is not centered never passes the upper edge, so that half is skipped for it.
2. **The common shape.** The first list of tables had 500 x 252 as its only table of stocks. The search for keys showed that stocks are the most common use, so five years of days joined the list.
3. **Fewer comparisons.** The first list had 104 and needed 26 parts. Only long comparisons with a large gain in the screens were removed. All that came near a loss are still here.

## A repair after the first session

Written on 2026-12-23, after one session on CPU 11 and before the one on CPU 14.

An independent audit found five calls where the new functions gave another answer than pandas. Two gave other numbers:

- **Times in one group that lie more than 292 years apart**, in nanoseconds, with `closed="left"` or `"neither"`. The arithmetic of pandas' loop wraps, and an end becomes -1. pandas then takes the end of the group. The new code
  took the position before the group, and `max` raised an error. Now such calls go to the old function.
- **A window of type `int8`** with `center=True` and a group of 127 rows or more. pandas raises an `OverflowError`, and the new code returned numbers. Now only `int` and `int64` windows take the new code.

Three raised an error of another type, and now all go to the old function: a centered window of 2^64 - 1 or more rows, `on` with fewer times than the table has rows if the times of a group both rise and fall, and a window of rows with too few times.
pandas takes the times of each group even for a window of rows, which does not use them. There the new functions raised a `ValueError` instead of an `IndexError`, and once returned a table for three rows and one time.

The random test had not found them, because its times spanned 40 days and its windows were Python integers. It has all five cases now, and five more planted errors.

The session on CPU 11 timed the functions before this repair, so it does not count, and both sessions run again. Its lowest median was 0.986, no comparison blocked, and the largest gain was 22 times. The seeds, limits and rules stay as they were.
The repair adds one minimum over the ends of the windows of a time, two comparisons, and for tables with times the largest position of a row in any group.

That last test costs time, 0.2 to 7% of a call in a rough run, and no comparison had a table with a time index and a window of rows. So we added four before any session of the repaired functions, `mean` at 1,000 x 10, 10,000 x about 10, 500 x 252 and 3 x 20.
In the same rough run, one process on a busy host, 1,000 x 10 gained 6 times there and 500 x 252 1.5 times. The times in the index of the result cost both functions more. None of the four is a primary comparison. All count for losses.
