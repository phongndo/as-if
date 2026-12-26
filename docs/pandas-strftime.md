# Dates as text in pandas

A patch to pandas formats each different day only once in `dt.strftime("%b %d, %Y")` and hands the text to all rows of that day. This assumes a stable locale during the call and an [eligible time zone](#what-it-does).
With 100,000 rows of ten years it is 19.5 to 19.7 times as fast for `%b %d, %Y`, 54.3 to 55.1 for `%B %Y` and 33.5 to 33.9 for `%I:%M %p`, in [two official sessions](#results) against the [development wheel](../benchmarks/pandas-strftime-plan.md) at `da086f86dcfd`.
For the full date, a user can do better on a complete column. In the
[separate comparison](#what-a-user-can-write-today), `factorize`
and `take` cost 72 to 73 ns per row against 88 to 89 with the patch.
With a day or a week in the format it is slower wherever each day occurs once, from 1,000 rows on: by 1 to 5%, up to 0.2 ms for 10,000 rows. There it looks for equal days and finds none.
A format that shows no more than the month, the weekday or the time of day can gain there too. In a daily series at midnight, for example, `%I:%M %p` has a single text.

**All four primary comparisons passed** under the [plan](../benchmarks/pandas-strftime-plan.md) on one thread of a Ryzen 9 9950X. The [reader](../benchmarks/pandas_strftime_evidence.py) also records ten expected losses and one small loss. Run `python3 -B benchmarks/pandas_strftime_evidence.py --history` with the full history in jj to verify the thresholds at the timed revision.
With 100,000 rows of ten years, `%B` takes 32 to 33 ns a row instead of 1,650 to 1,686, but `month_name` takes 10. `%A` takes 28 ns a row instead of 1,660 to 1,687, but `day_name` takes 8. Those two methods exist today, and they are faster than the patch.

It gains nothing for formats that mix the date with the time, for fewer than 1,000 rows, for columns that are more than three quarters missing, and for some [time zones](#what-it-does).
Two kinds of short columns are slower too. 1,000 rows of which all or 99% are missing take 3 to 4 µs more, because the look at the format and the count of the missing values show there.
With a format of the time, 1,000 rows that each have another minute take 31 to 50 µs more. That is possible up to 1,440 rows.

[Patch](../benchmarks/pandas/strftime.patch) ·
[Tests](../tests/pandas_strftime.py) ·
[Plan](../benchmarks/pandas-strftime-plan.md)

## What a user can write today

```sh
build/pandas-strftime/venv/bin/python -B benchmarks/pandas_strftime.py --today
```

Nanoseconds a row for 100,000 random times of ten years, one thread: the lower and the higher of two runs, one after each session on its core. The output is [kept](../benchmarks/evidence/pandas-strftime-today.txt), and the reader makes this table from it. Every way must give the same texts.

| | `%b %d, %Y` | `%B %Y` | `%B` | `%A` | `%I:%M %p` |
|---|---:|---:|---:|---:|---:|
| dt.strftime | 1,704 to 1,738 | 1,677 to 1,713 | 1,650 to 1,686 | 1,660 to 1,687 | 1,689 to 1,720 |
| dt.strftime with the patch | 88 to 89 | 30 to 31 | 32 to 33 | 28 | 50 to 51 |
| datetime.strftime in a loop | 980 to 995 | 970 to 982 | 941 to 957 | 940 to 951 | 972 to 989 |
| each day once, with factorize and take | 72 to 73 | 71 to 73 | 74 to 75 | 74 to 75 | |
| month_name, day_name and year | | 56 | 10 | 8 | |

The fourth way is the trick of the patch in three lines of a user's code, for a column without missing values:

```python
days = s.dt.normalize()
codes, found = days.factorize()
texts = pd.Series(found.strftime("%b %d, %Y").take(codes))
```

It is a little faster than the patch for `%b %d, %Y`, and the plain loop is faster than `dt.strftime` is today. The patch is the fastest for `%B %Y` and `%I:%M %p`. So a user who knows of this need not wait for the patch. It is for the call that people write.
`pyarrow.compute.strftime` could not be timed here.

## What it does

pandas' main formats the fields `%Y %m %d %H %M %S %f` in a loop of its own, since [pull request 71684](https://github.com/pandas-dev/pandas/pull/71684). Every other field, such as `%b`, `%A` or `%p`, sends the whole column to Python's `strftime`, one row
after the other. 71684 left that to the [issue about it](https://github.com/pandas-dev/pandas/issues/44764), which "stays open for the remaining directives / locale handling". The issue was closed with a later change that does not touch them.

The patch looks at the format first. If every field in it depends on the date alone, equal days have equal texts. So it numbers the days of the column with pandas' own `factorize`, lets the old code format one row of each, and
hands out the texts. If the format shows no more than the month and the year, or the weekday, it goes by these. If it shows only the hour and the minute, it goes by the minute of the day.
All of it is in one Python file, about 100 lines.

| Fields in the format | Equal texts for |
|---|---|
| Only `%b %B %h %m %y %Y %C` | each month of a year |
| Only `%a %A %u %w` | each weekday |
| These, and `%d %e %j %U %W %V %G %g %x %D %F` | each day |
| Only `%H %I %k %l %M %p %P %R` | each minute of the day |
| Anything else, or fields of both kinds | not looked for, the old way |

These go the old way as a whole column:

- fewer than 1,000 values that are not missing, or less than a quarter of the rows;
- a format without a slow field, or one that is no string;
- a year outside 1 to 9999, for which the old code raises, and with an offset also a time within two days of these ends or of those of the 64-bit numbers;
- a time zone that pandas has to ask for the offset of every value, such as dateutil's `tzlocal` or one from `ZoneInfo.from_file`, because the patch would ask it once more for each. It goes on only without a time zone, in UTC, with a fixed offset of `datetime.timezone`, and in a `ZoneInfo` with a name.
  That is what pandas makes of a name such as `"US/Eastern"`. UTC means the objects that pandas takes for it: `datetime.UTC`, `ZoneInfo("UTC")`, and those of pytz and dateutil. All other time zones of pytz and dateutil are left out as well;
- a time after 2037 in such a `ZoneInfo`, where the table that pandas has of it may end. A 9999-12-31 for "no end" does this to a column with a time zone, also to one with `ZoneInfo("Etc/UTC")` or `ZoneInfo("GMT")`. Without one, or in UTC as above, it changes nothing.
  A table that ends in 2037 ends with its last change of the clock, mostly in October or November, and the patch compares in UTC with the end of that year; no text depends on this, because pandas asks the time zone for the weeks between, at worst twice.

## Why the texts are the same

The text of a row is made by the same function as before, for the same format, in the same call. The patch only decides which rows share a text. That needs one fact for each field: it does not depend on more than the
key.

- **The fields.** The C standard lists for its fields the members of `struct tm` that each one reads. For those in the table these are the year, the month, the days and the weekday, or the hour and the minute. `%x` is an exception: the standard only calls it the
  date of the language. `%k`, `%l`, `%P` and the flags `-`, `_`, `0`, `^` and `#` are extensions of glibc. The tests have each field of the table with each flag in 10 languages, two of them also in an older character set, in the two forms of the C locale, and in a made-up language with empty names. `%c`, `%s`, `%z`, `%Z` and every other field are declined.
- **Languages.** The names come from Python in the same call. Nothing is kept for the next one, so a `setlocale` in between is seen. If another thread changes the language during a call, the names can be mixed. That is so today too.
- **Time zones.** The key is made from the local time that pandas computes for the column. On the day a clock is turned back, 1:30 occurs twice and has one text, because a format with `%z` or `%Z` is declined.
- **Errors.** If a year is out of range, the whole column takes the old way, so it is the same error.

This argument is in prose and rests on glibc. On other systems a field may read more than the standard says. That was not tried.

## Results

Two sessions on 2026-12-24, on CPU 11 and then CPU 14, at revision `274661fc`: 660 runs of 30 paired blocks, 55 comparisons, equal texts in every pair. The table has the lowest and the highest median of the runs in both. Above 1 the patch is faster.

| Column | Times as fast as pandas' main |
|---|---:|
| 100,000 rows, `%b %d, %Y` | 19.53 to 19.73 |
| 100,000 rows, `%B %Y` | 54.25 to 55.08 |
| 100,000 rows, `%I:%M %p` | 33.48 to 33.94 |
| 100,000 rows, a sum for each `%b %Y` with `groupby` | 40.82 to 41.74 |
| 20,000 rows and five columns, `to_csv` with `%d-%b-%Y` | 2.69 to 2.71 |
| 10,000 rows, five formats that show a day or less | 2.77 to 45.86 |
| 10,000 rows, `%b %d, %Y`, one year, 500 days, a tenth missing, or US time | 2.52 to 18.18 |
| 1,000 rows, `%B %Y`, `%A`, or all at midnight with `%I:%M %p` | 5.62 to 20.21 |
| 1,000 rows, `%b %d, %Y`, one year | 2.52 to 2.55 |
| 1,000 rows, `%b %d, %Y`, ten years | 1.10 to 1.11 |
| Fewer than 1,000 rows | 0.99 to 1.00 |
| Date and time in one format | 1.00 to 1.00 |
| Formats without a name | 0.99 to 1.01 |
| Each day once, all rows or a quarter, a third or half of them filled | 0.95 to 0.99 |
| 1,000 rows, each minute once | 0.97 to 0.98 |
| 1,000 rows, all or 99% of them missing | 0.94 to 0.96 |
| Nine tenths missing, and more rows with all or 99% missing | 0.98 to 1.00 |

Ten comparisons were expected to lose, and the plan has the page name them whatever the sessions give. In eight, with `%b %d, %Y`, each day occurs once: `day-daily-1000`, `day-daily-10000`, `day-half-2000`, `day-half-10000`, `day-third-3100`, `day-third-10000`, `day-quarter-4000` and `day-quarter-10000`.
Two have 1,000 rows with 1% or nothing filled: `day-few-1000` and `day-none-1000`. The plan has a floor for each, and no run was below it.

Other comparisons with one run below 0.95 in a session, which the plan allows as an accident: none.
Other comparisons in which nothing can be gained and whose median over all runs is below 0.98: `clock-minutes-1000`.

`python3 -B benchmarks/pandas_strftime_evidence.py --show` prints all 55 from the archives of [CPU 11](../benchmarks/evidence/pandas-strftime-11.tar.gz) and [CPU 14](../benchmarks/evidence/pandas-strftime-14.tar.gz).

## Which calls run it

`Series.dt.strftime`, `DatetimeIndex.strftime`, `to_csv(date_format=...)` and everything else that formats a column of `datetime64` with a format. `to_csv` formats about 100,000 cells at a time, so each piece of a table with more than 100 columns
has fewer than 1,000 rows and gains nothing. `Timestamp.strftime` formats one value and is not changed, nor are periods or time differences.

An open pull request, [73179](https://github.com/pandas-dev/pandas/pull/73179), changes how the same method picks a format if none is given. The two would have to be merged by hand, but neither needs the other. On
2026-12-24 we found no open issue or pull request that proposes what this patch does.

Two earlier tries to make `strftime` in pandas fast, [46116](https://github.com/pandas-dev/pandas/pull/46116) and [51298](https://github.com/pandas-dev/pandas/pull/51298), were closed as stale.

## Tests

`tests/pandas_strftime.py` runs both versions of the method in one process and compares every text, its type, the shape and type of the array, and the type, text and cause of every error. There the patch looks for equal days from one value on, not from 1,000, so that short columns test
it too. A check of its own asks for each length and share of missing values around the limit, and for each kind of format, whether the patch looks for equal days exactly where it should.

The other checks have

- every day from 0001-01-01 to 9999-12-31 with four formats, and the first and the last times of the calendar and of the 64-bit numbers among usual ones, in each of the four units, with and without a time zone;
- the end of 2037 in each of the four units, for five time zones with a name and four objects for UTC;
- every field of one ASCII character with several flags, the languages named above, and each change from one to another between two calls;
- all time zones around six changes of the clock, and a count of how often each is asked for an offset, which must not be more than with the old code;
- random formats, tables, and whole calls of pandas with each kind of text column.

[`--defects`](../tests/pandas_strftime.py) plants 28 errors, one at a time, and each must be found. Nineteen change a text or an error. The other nine test when the fast path runs. In these cases the patch looks for equal days or asks a time zone where it should not, or does not look where it should. Two further changes do neither, and must not be found.

In the six folders and files of pandas' own tests that `--own` runs, no test has 1,000 values with a slow field, so they pass without testing the patch at all. [strftime-tests.patch](../benchmarks/pandas/strftime-tests.patch) adds tests in pandas' form. `--own` runs both kinds with both versions of the method, and the added ones also
with each of the 19 planted errors that change a text. Each must make them fail.

Two additional controls cover gaps found in review. The fast path must skip a field with a width such as `%5b`. With a fixed offset it must leave a two-day margin at both ends of the date range. The checks detect accepting a field width and shortening the margin to two hours.

The tests cover sampled inputs. The argument above is informal. We have no machine-checked proof of the Python or the compiled code.

**What the tests did not see at first.** An earlier form of them missed three planted errors. `%z` and `%Z` counted as a day went unseen, because no column had two offsets on one day. `%c` went unseen, because no day occurred with two times.
A lost shape went unseen, because the last line of the method was not tested. A fourth planted error did nothing and was replaced. No check looked at mostly missing columns, for which the patch was slower than pandas at first. The texts were right there, so only timing could show it.

Two checks were older than the patch, and their formats mixed the date with the time. So each day of the calendar and each change of the language were tested, but only with the old code. Three planted errors that nobody found gave it away. Now a check fails if it never
reaches the new code.

An audit found two more things that no check asked for: a time zone that was asked twice for each row, and a whole column that one 9999-12-31 sent the old way. The texts were right there too.

## Limits

- The gain depends on how often a day occurs. With 1,000 rows from ten years most days occur once, and little is gained.
- A column that is less than a quarter filled could gain if each day occurs often, but it takes the old way.
- Memory is not measured yet. We expect that the call needs more at its peak than before if each day occurs once, for the numbers that are compared, and less if days repeat, because equal days share one text.
- Columns with a time zone of pytz or dateutil other than UTC gain nothing, although pandas has tables for most of them.
- One machine and one C library. macOS, Windows and musl were not tried.
