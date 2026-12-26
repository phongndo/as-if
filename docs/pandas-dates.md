# Dates that are not ISO in pandas

For eight explicit non-ISO formats, including `%m/%d/%Y %I:%M:%S %p`,
the patched `to_datetime` ran 9.5 to 21.1 times as fast as the pandas
3.1.2 wheel on 20,000 mostly distinct strings in [two sessions](#results).
`pyarrow.compute.strptime` is as fast or faster on clean columns of digits (24 to 44 ns a string against 34 to 44), though much slower for names of months, and with 365 different strings pandas' own cache comes close.
What the patch adds is pandas' own answers at that speed, by default and without another library, also for odd strings and for errors. Arrow's differ on 4 of our 22 odd strings.
It has a price: a column in which one string in 64 fits the format and the rest is garbage takes up to 11% longer, because the new loop then never turns itself off. A column of about 100 strings that all need the old way takes up to 7% longer.
The nanoseconds are from a screen of 100,000 strings, not from the sessions. All these numbers are for a `str` column with pyarrow installed, which pandas keeps in Arrow's form, so that it first has to make Python strings of it.
An `object` column holds the Python strings already. For 20,000 entries
it ran 23.9 to 24.7 times as fast as the wheel and 24.3 to 25.7 times
as fast as the local rebuild. A `str` column without pyarrow was not timed.

[Patch](../benchmarks/pandas/strptime.patch) ·
[Tests](../tests/pandas_dates.py) ·
[Plan](../benchmarks/pandas-dates-plan.md)

`pandas.to_datetime` has two parsers. ISO strings such as `2023-01-31 14:05:00` go through a small parser in C. Every other
format, such as `%m/%d/%Y %I:%M:%S %p` or `%d-%b-%Y`, is turned into a regular expression. For each string pandas matches
it, builds a dictionary of the fields and converts each field from a Python string.

The patch adds a loop in front of that. It walks through the format and the string once and writes the fields into the struct
that the ISO parser uses. If it cannot read a string completely, the regular expression reads it as before. After 64 such strings in a row it is off for the rest of the column. So the old code still
decides about every fault, and errors keep their text.

**Status: accepted by its [plan](../benchmarks/pandas-dates-plan.md).** Two official sessions on 2026-12-23 at revision `b95ae636`, one machine. Nothing was sent to pandas.

## Results

1,440 runs of 30 paired blocks each, 120 comparisons, CPU 11 and then CPU 14, one thread, equal bytes in every pair. Two parts were repeated because the host was busy. The table gives the lowest and highest median of the runs. The [driver](../benchmarks/pandas_dates.py) uses `str` with pyarrow for the plain strings. It converts the column to `object` for both the explicit `object` case and the case with a tenth missing. Above 1 the patch is faster.

| Column | Against the same source, built here | Against the wheel of pandas 3.1.2 |
|---|---:|---:|
| 20,000 plain strings, 8 formats | 9.5 to 21.2 | 9.5 to 21.1 |
| 20,000 strings, one digit where two could stand | 12.2 to 12.7 | 12.2 to 12.5 |
| 20,000 strings, a tenth missing | 23.1 to 24.0 | 22.6 to 23.8 |
| 20,000 strings of type `object` | 24.3 to 25.7 | 23.9 to 24.7 |
| 4,000 strings, every second one fits | 1.55 to 2.53 | 1.52 to 2.53 |
| 1,000 plain strings | 6.9 to 7.8 | 7.4 to 7.8 |
| 100 plain strings, 8 formats | 1.91 to 4.91 | 1.93 to 4.88 |
| 10 plain strings | 1.23 to 1.25 | 1.22 to 1.24 |
| One string | 1.03 to 1.04 | 1.03 to 1.04 |
| 20,000 strings that repeat, with pandas' cache | 1.10 to 1.11 | 1.11 to 1.11 |
| ISO strings, 1 to 4,000 | 0.99 to 1.06 | 0.99 to 1.05 |
| 4,000 strings that all need the old way | 0.95 to 1.14 | 0.93 to 1.08 |
| 100 such strings | 0.95 to 1.03 | 0.94 to 1.01 |
| One such string | 0.99 to 1.01 | 0.98 to 1.01 |
| **One string in 64 fits**, the others are words | 0.94 to 1.00 | 0.94 to 0.98 |
| **One string in 64 fits**, the others have tabs | 0.92 to 0.96 | 0.90 to 0.95 |

- **Two losses were expected** and had a floor of 0.85 in the plan: the last two rows. They are real, and a user with such a column loses up to 10% of the speed.
- **Two accidents.** The plan allows one run of six below 0.95 in a session. `europe-tabs-100`, 100 strings with tabs for spaces, had one at 0.946, and `ampm-around-4000`, text around the date with `exact=False`, one at 0.949.
- **Slower than the wheel in at least one run**, below 0.95: six comparisons, down to 0.90 for the last row and 0.93 for text around the date. The wheel is another build, so the plan lists these and lets the first column decide.

`python3 -B benchmarks/pandas_dates_evidence.py --show` prints all 120 from the archives.

## Which calls run it

The fast loop needs a single [eligible non-ISO format](#why-the-results-are-the-same).
It can apply to `to_datetime(format=...)` on a Series, a list or a
string and to `read_csv`, `read_fwf` or `read_sql` with `parse_dates`.
It can also apply if pandas infers such a format from the first string.

Not `astype("datetime64[us]")`, `DatetimeIndex(strings)`, `Timestamp(string)` or `format="mixed"`. They parse each string by itself, with other code.

pandas uses Arrow's parser in one place only. `read_csv(engine="pyarrow", date_format="...")`, with one string for all columns, gives the format to Arrow's reader. Every column that Arrow can read completely with it becomes
`datetime64[s]`, even if `parse_dates` does not name it. If one string of a column does not fit, or with a format for each column or with `%f`, the text comes back and goes through `to_datetime` as usual.
`to_datetime` itself never calls Arrow.

An open pull request of pandas, [70955](https://github.com/pandas-dev/pandas/pull/70955), also speeds up the parsing of dates. It is for strings *without* a format, in `parsing.pyx`, where `dateutil` reads them today.
It does not touch `strptime.pyx`, the only file of this patch, so the two do not collide and neither replaces the other.

## What a user can do today

```sh
uv pip install --python build/pandas-dates/venv/bin/python --target build/pandas-dates/more polars==2.2.0
build/pandas-dates/venv/bin/python benchmarks/pandas_dates.py --today --file 311.csv
```

Nanoseconds a string for 100,000 random times of five years, one thread, pandas 3.1.2, pyarrow 27.0.0, polars 2.2.0: the lower and the higher of two runs, on two cores and with the accepted patch.
[The output](../benchmarks/evidence/pandas-dates-today.txt) is kept, and the reader makes this table from it. Every way gave equal results on these clean columns.

| | `%m/%d/%Y %I:%M:%S %p` | `%d/%m/%Y %H:%M:%S` | `%m/%d/%Y` | `%d-%b-%Y` | `%B %d, %Y` | Odd strings that differ |
|---|---:|---:|---:|---:|---:|---|
| to_datetime | 799 to 807 | 687 to 688 | 474 to 482 | 511 to 516 | 568 to 592 | 0 of 22, 0 of 17 |
| to_datetime with the patch | 43 to 44 | 40 | 34 | 41 | 50 | 0 of 22, 0 of 17 |
| pyarrow.compute.strptime | 44 | 32 to 33 | 24 | 266 to 272 | 275 to 278 | 4 of 22, 3 of 17 |
| polars, str.to_datetime | 166 to 167 | 39 to 41 | 28 to 29 | 38 | 44 to 45 | 3 of 22, 2 of 17 |
| cut into ISO order with .str | 221 to 228 | 175 | 138 to 139 | | | 11 of 22, 7 of 17 |
| datetime.strptime in a loop | 2,776 to 2,783 | 2,453 to 2,512 | 2,088 to 2,151 | 2,200 to 2,271 | 2,241 to 2,314 | 1 of 22, 1 of 17 |
| to_datetime, only 365 different strings | 59 | 56 to 57 | 50 | | | |
| the same times as ISO text | 62 to 63 | 63 to 64 | 63 to 64 | 62 to 64 | 63 to 64 | |

The odd strings were parsed one at a time with `errors="coerce"`: 22 for the first format, 17 for the second. Arrow and polars accept a space in front and no space before `PM`, and read the year 23 as the year 23, not as a fault. Arrow and Python refuse the
second 60, which pandas counts as the next minute. So a user whose columns are clean and who has pyarrow or polars does not need this patch.

**A real file.** The first 80,000 rows of New York's 311 calls, as the city's portal exports them, with 44 columns and four of dates. The
[screen](../benchmarks/evidence/pandas-dates-today.txt) records the file
size and hash. The following command samples a changing data source
and cannot recover the original input by itself.

```sh
curl https://data.cityofnewyork.us/api/v3/views/erm2-nwe9/export.csv | head -c 75000000 > 311.csv
```

`read_csv` with `parse_dates` and `date_format`, then a few sums, went from 278 to 174 ms and from 284 to 177 ms in the two runs. With only four columns it went from 186 to 111 ms and from 190 to 109 ms. Our copy of the file is not in the repository, its size and hash are in the output. pandas' cache was on for three of the four columns, because most of their first 500
values are missing. All outputs were equal.

## Why the results are the same

A regular expression tries alternatives in order. For `%d` it tries two digits before one, and for `%B` a month's name. The loop takes the first alternative at each
field and never goes back. If this uses up the whole string, the expression would have found the same match first. If not, the loop gives no answer:

- a value out of range, such as a 13th month, the second 60, or 30 February;
- text before or after the date, tabs, or a character that is not ASCII;
- a letter in another case than in the format. Names of months and days are read in any case, as before;
- an offset with seconds.

Formats are declined once, before the loop: fields other than `%d %m %Y %y %H %I %M %S %f %p %b %B %a %z`, two sources for one value (`%H` with `%I`), formats that do not compile, and formats without a number, which a
missing value written as a name could match. The names of months, days and halves of the day come from Python's locale, as for the expression. A language whose names
are not ASCII, or whose months do not differ in their first three letters, keeps the old way.

Missing values, `datetime` objects and numbers inside a column were never read by the expression. The patch does not touch them, nor ISO strings.
Both loops read the elements of the array through its pointers. An array that C code made may hold NULL for some of them, and there they read None, as pandas does today.

## Tests

`tests/pandas_dates.py` runs random calls with the wheel's module and with the patched one in one process, and compares everything a caller can see: bytes, type, time zone, index, names, `attrs`, flags, warnings with
their lines, and exceptions with their text and cause. The calls mix formats that people use with strange ones, faults in the strings, missing values and other objects, `errors`, `exact`,
`utc`, `cache`, all four units, and eight kinds of input. A second check gives Python's `LocaleTime` the names of other languages and switches between them. A third covers the ends of the range of
nanoseconds, where one value means "missing". A fourth has arrays with NULL for some elements. Some columns consist of runs of strings that the loop can and cannot read, with lengths around 64. `--defects` plants 40 errors, one at a time, and each must be found.

pandas' own tests for `to_datetime`, its parsers, arrays and `read_csv` give the same with both modules on pandas' main, and the same tests cannot run here with either, for want of data files and of time zones for Arrow.

These are samples, not a proof for all inputs. The proof is only the argument above.

**What the tests did not see at first.** Of the first 41 planted errors, six were not found. Three were real gaps: random dates never fall on the one number that means "missing", nor on a local time that only its offset moves out of range.
The third check was written for those. One error was badly written, because the loop came back for the string that it was meant to skip, and was replaced. Two only removed tests that decline a format early, before the loop. Without them the
results stay the same, in 60,000 calls aimed at exactly those formats, so they are not errors. The list of this test had 38 then.
Its first run on pandas 3.1.2 missed two again, for want of an offset directly before digits and of a language that shortens two months alike. Both are in the calls now.

Then a reader of the patch found what no test had seen: an array with a NULL crashed the new module, because the loops did not test their pointers. No random call had such an array, since NumPy itself fills with None.
The fourth check and two more planted errors, one in each loop, are for that. All 40 are found.

## On Arm, a screen

One run on an Apple M5 Pro on 2026-12-23, the module with and without the patch built there by Apple's Clang 21, three columns for each comparison, five pairs. The host was not quiet and nothing checked it. [The output](../benchmarks/evidence/arm-screens.json) is kept. The random test above found no difference in
38,896 results.

| Column, with pyarrow | Speed of the patch |
|---|---|
| 20,000 plain strings, eight formats | 8.9 to 19.1 |
| 20,000 strings of type `object`, or a tenth of them missing | 21.8 to 23.7 |
| 100 strings | 1.9 to 4.7 |
| One string | 1.03 to 1.12 |
| 365 different strings, with pandas' cache | 1.08 to 1.12 |
| One string in 64 fits | 0.99 to 1.01 |

The lowest median of all 60 comparisons was 0.97, for 100 strings that all need the old way. So the losses on x86-64 hardly show there. A single run does not settle that.

## Limits

- A column whose first 64 strings are not in the format, though all others are, is as slow as before. Missing values do not count.
- A column of about 100 strings pays more than a longer one if the loop can read none of them, because it tries 64 before it is off.
- If one string in 64 fits, the loop is never turned off and gains almost nothing for its work. This is the slow case above. The plan has it as an expected loss, with a floor.
- pandas parses a repeated string once, if the first strings of a column show that it has many. Such columns gain almost nothing.
- With ten strings or fewer the rest of `to_datetime` takes most of the time.
- Without `format=` pandas guesses one from the first string and then runs the same loop. If it cannot guess, it reads each string with `dateutil`, and nothing changes. In 3.1.2 that happens for
  twelve-hour times unless the hour of the first string reads the same on a 24-hour clock.
- One machine and one compiler (GCC 14, SSE2), and [a screen on Arm](#on-arm-a-screen). The code has no vector instructions of its own.
