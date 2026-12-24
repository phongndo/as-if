# Dates that are not ISO in pandas: plan

Written on 2026-12-23, before the runs. Exploratory screens on the same machine guided it and are not evidence.
[What they changed](#what-the-screens-changed) is at the end.

**Question.** `pandas.to_datetime` reads ISO strings with a parser in C. Every other format goes through a regular expression and a Python
dictionary for each string. [`strptime.patch`](pandas/strptime.patch) puts a loop over the format in front of it. How much time does that save?

## Builds

| Arm | Module |
|---|---|
| `stock` | `strptime-stock`: `pandas._libs.tslibs.strptime` of the pandas 3.1.2 wheel, unchanged |
| `again` | `strptime-again`: its source, built here with GCC 14 and the flags of pandas' release build |
| `pass` | `strptime-pass`: the same source with the patch, built in the same way |
| `again-alt`, `pass-alt` | The same machine code, linked behind 32 bytes. `build_dates.sh` checks that `array_strptime` starts at another offset modulo 64 |

`pass` is compared with `again`, and `pass-alt` with `again-alt`: same source, compiler and flags without the change. Both are also compared with `stock`, which is what users
have. Only `again` decides about losses, because the wheel comes from another build. As a baseline `again-alt` is called `again_alt` in the records, because [`record.py`](record.py) allows no hyphen in that name.

[`build_dates.sh`](pandas/build_dates.sh) ends with a stamp: SHA-256 of its sources, of the compiler's version and of the five modules. The driver refuses to run if
any of them is missing or differs, and each part records the list. The reader ties every timed copy to it, and requires that a part loads one copy per
seed of its three modules and no other.

pyarrow 27.0.0 is installed, so pandas keeps a column of the type `str` in Arrow's form and first makes Python strings of it, in every arm. Most people with much data have pyarrow, and it is the harder case for the patch. Without it, and in
columns of the type `object`, the Python strings are there already, so the factor is larger. `object` and `missing` have such columns. Each part records the version and the storage.

Plain x86-64, as the wheels are. The rest of pandas and NumPy 2.5.5 come from their wheels. `strptime.pyx` of the release and of pandas' main at
`9670b9a7a8fd` differ only in comments for a linter.

**Other ways to parse such strings.** In two screens `pyarrow.compute.strptime` was as fast as the patch or faster on clean columns of digits, and much slower for names of months.
So the claim is not that such speed is new. It is that pandas' own function reaches it with the same results. Arrow has other rules for odd strings: a space in front, the second 60, a year with two digits.
`pandas.to_datetime` with ISO strings needs other data. Neither gives the same results for the same call, so neither is an arm. `pandas_dates.py --today` times them, and the [study](../docs/pandas-dates.md) reports that as a screen.

## Workloads

`pd.to_datetime` on a column of the type `str` with random times of five years, default arguments and `format=`. [`pandas_dates_cells.py`](pandas_dates_cells.py) lists the comparisons.

- Eight formats with 20,000 strings, all with 100, and one with 1, 10 and 1,000.
- `object` columns, 10% missing values, 1% of the strings `unknown` with `errors="coerce"`, no leading zeros, a format that pandas guesses, 365 different strings, and dates
  with the day first, so that half of the column fails.
- **Misses**: words in the first 64 strings, in the first 63, in every second one, and in 99% of them, and a column of `None` with `cache=False`. The new loop is off for the rest of a column after 64 misses in a row.
- **Expected losses**: one string in 64 fits, so that the new loop is never turned off. The others are words with `errors="coerce"`, or have tabs for spaces, which the regular expression reads.
- **Nothing to gain**: columns in which every string needs the regular expression or is refused by it, at 1, 100 and 4,000 strings. One letter too many, another format, words, text around the
  date with `exact=False`, tabs for spaces, an offset with seconds, `%Z` and `%j`. ISO strings are here too: they run in the same function, which the patch changes.

All these words differ, such as `word 17`. pandas parses each different string once if a column of more than 50 repeats many, and then hardly any of the loop is timed. Only the 365 different strings are meant to do that.
The driver asks pandas about every column and refuses one that would go the other way.

Twelve-hour times are not in the guessed columns, because pandas 3.1.2 guesses `%I` and `%p` only if the hour of the first string reads the same on a 24-hour clock.

## Protocol

[Paired blocks](README.md), 30 per comparison, both placements, three seeds, a fresh copy of every module for each seed, byte equality of every output, sessions on CPU 11 and then
CPU 14 at one revision. One thread. A session runs in 8 [parts](parts.py) of about 25 seconds. A part holds the three seeds of whole comparisons with one arm and one baseline.
A part is repeated only if the driver rejects it for its host, and the archive lists each such rejection.

## Decisions

A run is one comparison with one seed, placement and session, so a comparison has 12 runs.

- **Primary**: `%m/%d/%Y %I:%M:%S %p`, `%d/%m/%Y %H:%M:%S` and `%m/%d/%Y` with 20,000 strings. A gain counts if the 95% interval of all 12 runs lies above 3, against `stock` and against
  `again`. Each is judged alone.
- **A loss** is a median ratio below 0.95. A comparison blocks if at least two of the six runs of one session lose against `again`. One such run alone is listed as an accident.
  No comparison is a control: the patch changes the function that all of them run.
- **The two expected losses** have a floor instead: one run below 0.85 against `again` blocks. Above it they are listed as what they are.
- **Against the wheel** every comparison with a run below 0.95 is listed as slower than the wheel. That blocks nothing.
- One machine and one thread. Nothing is claimed for other CPUs, other compilers or other languages than English.

## What the screens changed

In the order in which it happened, before any official session. None of this is evidence.

1. **Runs of spaces.** The first version read exactly one space for a space in the format. C's `ctime` pads the day with a second one, so almost a third of such strings took the
   old way. The expression takes a run of spaces as its first choice, so the loop does that too.
2. **Columns in which no string fits.** The first version tried the new loop on every string, then, after 32 misses in a row, on every 16th. A test with rules fixed beforehand ended it: with words, or with strings of another
   format, it lost 6 to 8% in one of two places. In the second version the new loop is off for the rest of the column after 64 misses in a row, and the old loop is a function of its own. It was timed once more, with rules, seeds and
   comparisons fixed before it was written. A third version was ruled out.
   In that second test, six runs of 83 comparisons, none had a single run below 0.95.
3. **The two expected losses.** They were timed beside that test, outside its fixed list. With `errors="coerce"` the ratio was 0.89 to 0.95 in all six runs, with tabs 0.96 to 0.99. Had the first been on the list, it would have
   ended the patch. So it is here under a name of its own and with a floor, and the code was not changed for it.
4. **Losses against the wheel** blocked in a draft of this plan. They are only listed now.
5. **NULL.** A reader found that an array with a NULL element crashed the second version, where pandas reads None. Both loops test the pointer now. Nothing else in them was changed.
   The test costs nothing on average, but about 2% in three comparisons that mostly run the old loop: 64 words before the dates, text around the date, and one string in 64 that fits, with tabs.
6. **Columns in pandas' cache.** Until the trial of the parts every miss was the same word. So pandas' cache read the columns with every second string, with 1% and with one string in 64 that fits, and the last of them, an expected loss, came out as a gain of 1.12 to 1.14.
   Now the words differ, and the driver checks it. In a second trial the expected loss was at 0.936 to 1.022.
7. **100 strings with tabs.** In the first trial the six ratios of this comparison against `again` were 0.944 to 0.974, in the second 0.958 to 0.976. The new loop tries 64 of the 100 strings in vain, so columns of about this length pay the most. If two of six fall below 0.95, it blocks.
   The rule, the comparison and the code were left as they are, because the numbers were known by then.
8. **Fewer comparisons.** Quiet time is scarce, so a session has 8 parts and no column has more than 20,000 strings.
