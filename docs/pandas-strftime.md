# Dates as text in pandas

A patch to pandas formats each different day only once in `dt.strftime("%b %d, %Y")` and its like, and hands the text to all rows of that day. The texts are the same.
With a day or a week in the format it is slower wherever each day occurs once, from 1,000 rows on: by 1 to 6%, up to 0.3 ms for 10,000 rows. There it looks for equal days and finds none.
A format that shows no more than the month, the weekday or the time of day can gain there too. In a daily series at midnight, for example, `%I:%M %p` has a single text.

**The official sessions of the [plan](../benchmarks/pandas-strftime-plan.md) have not run yet**, so the two numbers above are from its rehearsal, and the page has no other times.
With 100,000 rows of ten years, `%B` takes … ns a row instead of …, but `month_name` takes …. `%A` takes … ns a row instead of …, but `day_name` takes …. Those two methods exist today, and they are faster than the patch.

It gains nothing for formats that mix the date with the time, for fewer than 1,000 rows, for columns that are more than three quarters missing, and for some [time zones](#what-it-does).
A short column with nearly nothing in it is slower too, by some microseconds, because the look at the format and the count of the missing values show there. So is a format of the time if each row has another minute, which is possible up to 1,440 rows.

[Patch](../benchmarks/pandas/strftime.patch) ·
[Tests](../tests/pandas_strftime.py) ·
[Plan](../benchmarks/pandas-strftime-plan.md)

## What a user can write today

```sh
build/pandas-strftime/venv/bin/python -B benchmarks/pandas_strftime.py --today
```

Nanoseconds a row for 100,000 random times of ten years, one thread: the lower and the higher of two runs, one after each session on its core. The output will be kept, and the reader makes this table from it. Every way must give the same texts.

| | `%b %d, %Y` | `%B %Y` | `%B` | `%A` | `%I:%M %p` |
|---|---:|---:|---:|---:|---:|
| dt.strftime | … | … | … | … | … |
| dt.strftime with the patch | … | … | … | … | … |
| datetime.strftime in a loop | … | … | … | … | … |
| each day once, with factorize and take | … | … | … | … | |
| month_name, day_name and year | | … | … | … | |

The fourth way is the trick of the patch in three lines of a user's code, for a column without missing values:

```python
days = s.dt.normalize()
codes, found = days.factorize()
texts = pd.Series(found.strftime("%b %d, %Y").take(codes))
```

In our trial it was a little faster than the patch for `%b %d, %Y`, and the plain loop was faster than `dt.strftime` is today. The patch was the fastest for `%B %Y` and `%I:%M %p`. So a user who knows of this need not wait for the patch. It is for the call that people write.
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

Not yet. The table will give the lowest and the highest median of the runs in both sessions. Above 1 the patch is faster.

| Column | Times as fast as pandas' main |
|---|---:|
| 100,000 rows, `%b %d, %Y` | … |
| 100,000 rows, `%B %Y` | … |
| 100,000 rows, `%I:%M %p` | … |
| 100,000 rows, a sum for each `%b %Y` with `groupby` | … |
| 20,000 rows and five columns, `to_csv` with `%d-%b-%Y` | … |
| 10,000 rows, five formats that show a day or less | … |
| 10,000 rows, `%b %d, %Y`, one year, 500 days, a tenth missing, or US time | … |
| 1,000 rows, `%B %Y`, `%A`, or all at midnight with `%I:%M %p` | … |
| 1,000 rows, `%b %d, %Y`, one year | … |
| 1,000 rows, `%b %d, %Y`, ten years | … |
| Fewer than 1,000 rows | … |
| Date and time in one format | … |
| Formats without a name | … |
| Each day once, all rows or a quarter, a third or half of them filled | … |
| 1,000 rows, each minute once | … |
| 1,000 rows, all or 99% of them missing | … |
| Nine tenths missing, and more rows with all or 99% missing | … |

Ten comparisons are expected to lose, and the page names them whatever the sessions give. In eight, with `%b %d, %Y`, each day occurs once: `day-daily-1000`, `day-daily-10000`, `day-half-2000`, `day-half-10000`, `day-third-3100`, `day-third-10000`, `day-quarter-4000` and `day-quarter-10000`.
Two have 1,000 rows with 1% or nothing filled: `day-few-1000` and `day-none-1000`. The plan sets a floor for each.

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

`--defects` plants 26 errors, one at a time, and each must be found. Nineteen change a text or an error. The other seven only cost time: the patch looks for equal days or asks a time zone where it should not, or does not look where it should. Two further changes do neither, and must not be found.

In the six folders and files of pandas' own tests that `--own` runs, no test has 1,000 values with a slow field, so they pass without testing the patch at all. [strftime-tests.patch](../benchmarks/pandas/strftime-tests.patch) adds tests in pandas' form. `--own` runs both kinds with both versions of the method, and the added ones also
with each of the 19 planted errors that change a text. Each must make them fail.

These are samples, not a proof for all inputs. The proof is only the argument above.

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
