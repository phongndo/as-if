# Dates as text in pandas: plan

Written on 2026-12-24, before the runs. Exploratory screens on the same machine guided it and are not evidence. Their output is [kept](evidence/pandas-strftime-screens.tar.gz), and [`pandas_strftime_screens.py`](pandas_strftime_screens.py) takes from it what this plan says of them.
[What they changed](#what-the-screens-changed) is at the end.

**Question.** `dt.strftime` with a name in the format, such as `%b %d, %Y`, calls Python's `strftime` for every row.
[`strftime.patch`](pandas/strftime.patch) calls it once for each different day, month, weekday or minute and hands the texts out. How much time does
that save, and what does it cost where nothing can be saved?

## Arms

| Arm | Files |
|---|---|
| `stock` | The nightly wheel 3.2.0.dev0+984.gda086f8 of pandas for x86-64 and Python 3.14, untouched |
| `pass` | The same wheel with one changed Python file, `pandas/core/arrays/datetimes.py` |

The release 3.1.2 cannot be the baseline. pandas' main has formatted numeric fields in a loop of its own since pull request 71684, and the patch is for what that loop leaves. At the
commit of the wheel, `da086f86dcfd`, `datetimes.py` and `tslib.pyx` are those of main at `9670b9a7a8fd`.

Nothing is compiled here, so no compiler and no flag of ours is in either arm. [`build_strftime.sh`](pandas/build_strftime.sh) unpacks the wheel twice, patches one copy, and
stops unless the two differ in that file alone. It ends with a stamp: SHA-256 of its sources, of the wheel, and of the lists with the hash of every
file of both copies. The driver checks all of them before each part, and the reader knows the stamp.

Both arms run in one process on the same columns. **Two arrangements** take the place of two link orders, which Python code does not have. In `pass` pandas is imported from the untouched
wheel, and the patched file is loaded beside it and lends its method. In `pass-alt` it is the other way round. The driver first compares the code of all functions of the two files and refuses to
run if more than the changed method and the new one differ. A small function in front of the method chooses the arm, for both alike. It takes the place of a change to the class itself, because
CPython 3.14 stops caching the attributes of a class after 1,000 changes (`MAX_VERSIONS_PER_CLASS` in `typeobject.c`). Each seed has a fresh copy of the wheel's
`tslib`, the module with the loop, and both arms use it.

pyarrow 27.0.0 is installed, so the texts end in Arrow's form. Most people with much data have pyarrow, and that work is the same in both arms, so it is the harder case
for the patch.

## Workloads

`Series.dt.strftime(format)` on a column of `datetime64[us]`. [`pandas_strftime_cells.py`](pandas_strftime_cells.py) lists the comparisons.

- **What the patch is for**: random times of ten years with 100,000 rows and three formats, five more formats with 10,000 rows, a single year, 500 days for each of many shops, a tenth missing, and a column in US time.
- **Two programs**: a sum for each month, `d.groupby(d["when"].dt.strftime("%b %Y"))["amount"].sum()` with 100,000 rows, and `to_csv(date_format="%d-%b-%Y")` of a table with five columns and 20,000 rows, which is
  one of the chunks that pandas formats at a time.
- **At the limit**: the patch looks for equal days from 1,000 values on, if they are at least a quarter of the rows. With 1,000 rows of ten years few days repeat, so hardly anything is gained there.
- **Kept calls**, in which nothing can be gained and which may lose:
  - fewer than 1,000 rows;
  - formats that mix the date with the time, which the patch declines;
  - formats without a slow field, such as `%Y-%m-%d`, which it declines too;
  - a column with a different minute in each row;
  - columns that are less than a quarter filled, which the patch leaves alone.
- **Expected losses**: columns in which each day occurs once, full or a half, a third or a quarter filled, from 1,000 filled rows on, and 1,000 rows of which all or 99% are missing.

**Inputs in turn.** Each comparison has as many different columns as make 64 MiB with their texts, at most 256, and both arms take them in the same order. Calls of 16 ms or more have 16 columns. No comparison keeps a
single one. The result of every last call of a block is compared with that of the untouched wheel for the same column: all bytes of the texts, their lengths, the missing values, the type, the
name and the index.

**What a user can write today.** `pandas_strftime.py --today` times it once after each session, on the same core: `month_name`, `day_name` and the year joined by hand, the trick of the patch in three lines, and Python's `strftime` in a loop. The output is kept as `evidence/pandas-strftime-today.txt`, and the page has
its table near the top. In the trial `month_name` and `day_name` were faster than the patch for `%B` and `%A`, and the three lines were a little faster for `%b %d, %Y`. These ways need other code for each format, so none is an arm. They decide nothing. `pyarrow.compute.strftime` could not be timed on this host.

## Protocol

[Paired blocks](README.md), 30 per comparison, both arrangements, seeds 11, 29 and 47, sessions on CPU 11 and then CPU 14 at one revision. One thread. A session runs in 14 [parts](parts.py). They are cut by an estimate of their length, which decides nothing.
A part holds whole comparisons of one arrangement with their three seeds. It is repeated only if the driver rejects it for its host, and the archive lists each such rejection. Every block is in the archive, with
the page faults that it had. They decide nothing: the untouched arm makes 100,000 strings in a call, and memory for them is part of its cost.

## Decisions

A run is one comparison with one seed, arrangement and session, so a comparison has 12 runs.

- **Primary**: a gain counts if the 95% interval of all 12 runs lies above the limit. Each limit is at most half of the lowest value that the screens gave, or for the last one the rehearsal.

| Comparison, 100,000 rows of ten years | Screens or rehearsal | Limit |
|---|---:|---:|
| `%b %d, %Y` | 19.1 to 19.3 | 8 |
| `%B %Y` | 47.0 to 49.4 | 23 |
| `%I:%M %p` | 30.7 to 31.1 | 15 |
| A sum for each `%b %Y` | 41.1 to 41.5 | 20 |

- **A loss** is a median ratio below 0.95. A comparison blocks if at least two of the six runs of one session lose. One such run alone is listed as an accident. This holds for every comparison but the expected losses, the kept ones too.
  There are no controls.
- **Two classes of expected losses** have a floor for every single run instead: one run below it blocks. The page names all ten comparisons beside the gains, whatever the sessions give.
  - **Each day once, floor 0.93.** The patch looks for equal days and finds none. That is a property of the patch and not noise, so the rule for losses, which allows for noise, does not fit. In the rehearsal they were slower by 1 to 6%, up to 0.3 ms for 10,000 rows. The floor is 7.5% more time.
    The fewer rows are filled, the less other work there is to set against that. Below a quarter the patch does not look.
  - **1,000 rows, all or 99% missing, floor 0.90.** The call is so short that it shows when the patch looks at the format and counts the missing values.

| Expected loss | Rehearsal, `pass` | Rehearsal, `pass-alt` | pandas takes | The patch takes more |
|---|---:|---:|---:|---:|
| `day-daily-1000` | 0.975 to 0.976 | 0.971 to 0.974 | 1,745 µs | 46 µs |
| `day-daily-10000` | 0.993 to 0.994 | 0.988 to 0.992 | 16,965 µs | 133 µs |
| `day-half-2000` | 0.957 to 0.958 | 0.946 to 0.963 | 1,802 µs | 76 µs |
| `day-half-10000` | 0.974 to 0.978 | 0.969 to 0.974 | 8,753 µs | 225 µs |
| `day-third-3100` | 0.955 to 0.956 | 0.953 to 0.956 | 1,867 µs | 87 µs |
| `day-third-10000` | 0.967 to 0.973 | 0.967 to 0.969 | 5,915 µs | 186 µs |
| `day-quarter-4000` | 0.951 to 0.955 | 0.951 to 0.955 | 1,846 µs | 91 µs |
| `day-quarter-10000` | 0.962 to 0.963 | 0.961 to 0.966 | 4,547 µs | 168 µs |
| `day-few-1000` | 0.951 to 0.958 | 0.943 to 0.949 | 67 µs | 4 µs |
| `day-none-1000` | 0.933 to 0.942 | 0.934 to 0.944 | 45 µs | 3 µs |

  The rehearsal was on 24 December 2026 at 13:06, its second arrangement at 13:21. A quarter filled was an expected loss before it. The two short columns were ordinary comparisons until the rehearsal showed 0.933 to 0.958. Under the ordinary rule `day-none-1000` would have blocked.
  The other six were ordinary until an audit of the package on the same day. All floors were set before any session, and none moves after the first one.
  They are in the file with the comparisons. The reader knows its hash, and where the history is at hand it also requires the same file at the timed revision. CI does not have the history, and the reader has to print the same there. So only `pandas_strftime_evidence.py --history` shows that the revision was compared: it fails where the revision is missing.
- **Small losses.** Any other kept comparison whose median over all 12 runs is below 0.98 is named on the page. That blocks nothing.
- **Times and order.** The reader requires that the parts of a session ran one after the other, in order, and that the session on CPU 11 ended before that on CPU 14 began. All runs of a comparison with one seed must have had the same columns and the same texts.
- **Errors that all parts share** do not show when parts are compared with each other. So the reader has constants for the revision, whole; for the version of Python and of each package; for the wheel, the lists of both copies and `tslib`; and for the columns.
  `pandas_strftime.py --inputs` computes the last one without timing anything: one hash over the columns and the wheel's texts of all comparisons and seeds. It also refuses an archive in which an earlier try of a part is missing from the list of rejections.
- **After a refusal** the rule in the [protocol](README.md#after-a-refusal) holds: one attempt with a changed program, and its reason written first.
- One machine and one thread. Nothing is claimed for other CPUs, for macOS or Windows, or for other C libraries.

## What the screens changed

In the order in which it happened, before any official session. None of this is evidence.

1. **Five versions in C** came first. They kept the names of the months, days and halves of the day for the length of a call and put the texts together. One of them made numeric formats, which nobody wanted to change, slower. The last was a module of its own that also helped formats
   that mix date and time. It was much longer than this patch, which is one Python file and no new compiled code, and was dropped for it.
2. **The day alone as key** gained nothing on a daily series with `%B`, `%b %Y` or `%A`. **Version (c)**, the one kept, takes the month or the weekday as key if the format shows no more. The terms were fixed first: twice as fast on
   daily data from 1,000 rows on, and no comparison below 0.95.
3. **(c) missed the second term as it was worded.** Of 669 values from the first three seeds, two were below 0.95: `%Y-%m` with 100,000 rows at 0.85 (seed 29, ten years) and at 0.93 (seed 11, one year). The patch declines that format after one
   test of its text, and a control of the wheel's method against its own copy gave 0.98 to 1.00, so neither the patch nor the control explains them.
4. **The six-seed form of the rule** was fixed after that and before three more seeds were run: out only if a comparison has two or more of six values below 0.95. No comparison had. The two low values did not come back. This is the rule of the
   decisions above, and the first wording stays missed.
5. **Mostly missing columns.** No screen had a mostly missing column. While this plan was written, a calculation from the old numbers showed that (c) would lose there, because its limit counted all rows. The limit now counts the values that are not
   missing, and asks for a quarter of the rows. A tenth was considered first and dropped by calculation. One run then had 20 columns, in 19 of them each day once, with three seeds and one rule fixed before: the change is out if a column has two values below 0.95. It stayed in.
   (c) was at 0.62 with one date in 1,000 rows and at 0.84 with 1,000 dates in 100,000. The changed patch was never below 0.95. Its lowest value, 0.951, was with exactly a quarter filled. So that is a comparison here, and an expected loss.
6. **The format first.** In that run `%Y-%m-%d` with 1,000 rows was at 0.96, and with (c) at 0.99, because the missing values were counted before the format was looked at. The patch now looks at the format first. That changes no decision, only the time. The
   rehearsal of the sessions, on 24 December at 13:06, was the first to time this form. `%Y-%m-%d` was at 0.98 to 1.00 again. But 1,000 rows that are all missing had been at 0.96 to 0.97 and fell to between 0.933 and 0.942, because their format is now looked at too. `%Y-%m-%d` is the more common call, so this order
   stayed, and the empty column and the one with 1% filled became expected losses.
7. **The second arrangement** was timed once before the sessions, for all comparisons with 1,000 to 3,100 rows and all in which nothing can be gained. It agreed with the first. One value of a comparison that was ordinary then was below 0.95: 2,000 rows, half filled, each day once,
   at 0.946 for seed 11, and at 0.957 to 0.963 in the five other runs.
8. **An audit** read the package on 24 December, before any session, and changed three things. All columns with each day once became one class of expected losses. The patch no longer looks for equal days in a time zone that pandas asks for the offset of every value, because it asked such a zone twice, nor in one of pytz or dateutil other than UTC.
   And it looks for them in the whole range of years, 1 to 9999, if there is no time zone. Before, one 9999-12-31, which often stands for "no end", sent the whole column the old way. The rehearsal had the patch without the last two changes. They touch no comparison here but by one more test of the time zone.
   The final patch and driver ran for the first time on 24 December from 17:03 to 17:04: parts 3 and 6 on CPU 11, to try the way through the archive. That run decides nothing, and its output is not kept here. All floors had been set before it.
9. **The baseline of the screens** was a build of `tslib` made here with other compiler options, in both arms, on Python 3.13. The rehearsal and the sessions have the wheel's own module and Python 3.14.
