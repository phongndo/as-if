# Correlation in pandas: plan

Written on 2026-12-22 and changed on 2026-12-23, before the runs. Exploratory screens on the same machine
guided it and are not evidence. [What they changed](#what-the-screens-changed) is at the end.

**Question.** [`shared_corr.pyx`](pandas/shared_corr.pyx) is a module beside pandas' own with versions of
`nancorr` and `nancorr_spearman` that take many pairs of columns side by side and
return the same words. How much time does that save in `DataFrame.corr` and `cov`?

## Builds

| Arm | Modules |
|---|---|
| `stock` | `algos-stock`: `pandas._libs.algos` of the pandas 3.1.2 wheel, unchanged |
| `again` | `algos-again`: its source, built here with GCC 14 and the flags of pandas' release build |
| `pass` | `corr-pass`: the new module, built in the same way. For small tables it calls `nancorr` of `algos-again` |
| `again-alt`, `pass-alt` | The same, compiled with `-falign-functions=64`. `build.sh` checks that the functions start at another offset modulo 64 |

`pass` is compared with `again`, and `pass-alt` with `again-alt`. All four are compared with `stock`. As a baseline `again-alt` is
called `again_alt` in the records, because [`record.py`](record.py) allows no hyphen in that name.

`build.sh` ends with a stamp: SHA-256 of its sources, of the compiler's version and of the five modules. The driver
refuses to run if any of these files is missing or differs, and each part records the list. The reader ties every timed copy to it, and
requires that a part loads one copy per seed of `stock`, of one `again` and of the `pass` beside it, and no other module.

Plain x86-64, as the wheels are. The rest of pandas and NumPy 2.5.5 come from their wheels.

**How the wheel was built.** Its module names GCC 14.2.1 (Red Hat 14.2.1-11) and Cython 3.3.2. It does not record its flags.
`build.sh` uses GCC 14.4.0, the same Cython, and the flags of pandas' release build. So `stock` and `again` have the same source and are
still two different programs.

**Two baselines.** `again` is the same source, compiler and flags without the change, so it says what the change does. `stock` is what users
have. Every ratio against either is published. `stock` is also the strongest baseline with the same words. A matrix product is faster on tables
without missing values, and gives other words. It is no arm, because the driver compares
outputs. The [study](../docs/pandas-corr.md) reports it from a screen.

## Workloads

`corr()`, `cov()` and `corr(method="spearman")` on normal data with one common factor. Seven kinds of
missing values: none, the first row (as after `pct_change`), gaps in every 20th column, five start
dates, a start date per column, and 1% or 20% at random. At 100,000 x 5 there are two more: the first row, and in one
column also the last five rows (`late`) or five rows in the middle (`middle`). [`pandas_corr_cells.py`](pandas_corr_cells.py)
lists the comparisons. Tables go from 3 x 3 to 10,000 x 100, 504 x 500 and 100,000 x 5. 2,520 rows are ten
years of trading days. One to four columns are included with 100,000 rows (Spearman: 10,000), and so are tables next
to the limits below which `nancorr` keeps its old loop.

Larger tables are left out, because a comparison takes 90 pairs of calls and one call of the old
function takes 0.6 seconds at 2,520 x 500 and 4 seconds for Spearman at 10,000 x 100. The study
reports those from a screen and says so.

## Protocol

[Paired blocks](README.md), 30 per comparison, both placements, three seeds, a fresh copy of every
module for each seed, byte equality of every output, sessions on CPU 11 and then CPU 14 at one
revision. One thread.

A session runs in 30 [parts](parts.py). A part holds the three seeds of whole comparisons in one
placement and takes 20 to 40 seconds. The last two compare `again` and `again-alt` with `stock`. The expected times in `pandas_corr_cells.py` only set where the
list is cut. All limits hold for each part by itself. A part is repeated only if the driver rejects it for its
host, and the archive lists each such rejection.

## Decisions

A run is one comparison with one seed, placement and session, so a comparison has 12 runs.

- **Primary**, all against `stock`: `corr` at 2,520 x 100 with the first row missing, `corr` at 2,520 x 100 with 1%
  missing at random, and `corr(method="spearman")` at 252 x 100 with 1% missing at random. A primary gain counts if the 95%
  interval of all 12 runs lies above 1.5. Each is judged alone. Tables without missing values are not
  primary, because [pandas PR 71928](https://github.com/pandas-dev/pandas/pull/71928) covers them in another way.
- **A loss** is a median ratio below 0.95. A comparison blocks if at least two of the six runs of one session
  lose. One such run alone is listed as an accident. The [plan of LinRec](lin-rec-plan.md#what-changed-after-the-first-sessions)
  says why. Every loss is listed in the study.
- **Controls**: tables in which no new function runs. These are `corr` and `cov` below 16 columns or below 65,536 rows times pairs, and `cov` without
  missing values, where pandas calls `np.cov`. `pass` and `again` then run the same function of the same file, and `pass` adds one comparison
  of sizes. The driver counts the calls of the new functions for each arm and seed, stops if they do not follow this rule, and records the
  list of controls. The reader refuses another list, or another module. Against `stock` such a table shows the build and that one comparison. A loss in a control
  is listed and does not block. 64 of the 168 tables are controls. The reader prints the ratios of all of them, and the study gives the worst.
- Eleven controls near the line are compared three ways: `pass` with both baselines, and `again` with `stock`.
- For all other tables, a comparison with `again` is the new code against the rebuilt source. It is no control.
- One machine and one thread. Nothing is claimed for other CPUs, other compilers or a pandas built for AVX2.

## What the screens changed

In the order in which it happened, all before any official session. None of this is evidence, and none of these numbers may be quoted as a result.

1. **Few columns that miss different rows.** At 100,000 x 5 with 20% missing at random the new path ran at 0.91 to 0.96 times the speed of the
   wheel. Such tables keep the old loop since.
2. **One to three columns.** One and two columns still took the new path. At 100,000 rows they ran at 0.50 to 0.57 times (one column) and 0.68 to
   0.72 times (two) the speed of the wheel. No comparison of the first plan had fewer than three columns, so its sessions would not
   have shown this. Those comparisons are in the list now. Three columns gave 1.12 to 1.20 times at 100,000 rows, but later 0.95 to 0.97 times
   at 350. Hence the limit of four columns.
3. **Ten columns with a start date each.** At 1,000 rows one of six runs was at 0.944. Hence the limits of 16 columns and 65,536 rows times pairs for
   columns that miss different rows. This gives up 2.1 to 2.2 times when one column of ten has gaps of its own.
4. **Spearman** at 1,000 x 10 took about four times as long with the first row missing as without missing values, and was at 1.01 to 1.04 times the speed of the
   wheel there. The likely cause is that `argsort` is slow for a column with NaN. NaN sorts as infinity now, which gave 3.3 times.
5. **The test whether all columns miss the same rows.** It lets fewer than 16 such columns take the new path. That is the shape of `pct_change().corr()`.
   Its first form read the whole table if columns first differed near the last row: 0.93 to 0.97 times the wheel. The second counted the values
   first, but as bytes: 0.86 to 0.91 times. The third counts booleans, then compares rows from both ends.
6. **A first rule for the third form, and why it was replaced.** It was fixed before the timing: two of six runs below 0.95 against the wheel in any table that needs
   the test, and the test goes. In one of three short sessions 100,000 x 5 with 20% missing had two such runs, at 0.948 and 0.949, so **the rule fired**. But
   counting takes about 0.3% of that call, and against `again` an earlier form was at 1.00 to 1.01 times there. The rule was meant
   to find the cost of the test, and the wheel cannot show that. The loss came with the build. From this came the second baseline. At 05:19 an exception was
   decided as well: a loss against the wheel would not block if `again` lost against it in the same table and session. It was never applied to an official session.
7. **The second rule** was fixed before its own timing, but with the sessions above in hand. The test stays if in three more sessions against `again` no
   table that needs it has two of six runs below 0.95, and the median of the 18 runs is at least 0.97 in each. Otherwise it goes for good.
   `middle` had a median of 0.9698 against `again` in the sessions above, so this was known to be close.
   **The test failed and is gone.** `middle` had a median of 0.9693, and 1,000 x 10 with five start dates had two runs of six below 0.95 in one session. With it goes the
   gain for fewer than 16 columns that miss the same rows: 1.4 to 3.8 times in these sessions.
8. **The old loop depends on its place.** In those three sessions the version without the test ran at 0.92 to 0.99 times `again` in one place and at 0.99 to 1.05
   times in the other, at 1,000 x 10 with 20% missing. With a start date per column it was the other place that lost, 0.95 to 0.99 times. Both ran
   pandas' own loop there, but in a changed `nancorr` at another address. By the rule above such tables would probably have blocked a session.
   A softer rule for them was proposed and **not taken**: a loss of speed is a loss, wherever it comes from.
9. **So the cause was removed.** The new code left `algos.pyx` and became a module of its own, and one comparison of sizes chooses before either
   function is entered. Small tables run the same function of the same file as without the change, so they are controls now. The exception for the wheel fell away with this
   design: two of six runs below 0.95 against either baseline block, wherever new code runs. The sizes do not tell whether values are missing, so tables without any
   also need 16 columns now. This gives up as much as 4 times for 4 to 15 columns.
10. **Single slow runs.** Now and then some or all blocks of a run take about twice as long in one arm. It hit the wheel's function as well as the
   new one, only in tables with start dates, and it can begin or end in the middle of a run. The cause is not known.
11. **A first official session that no archive takes.** It ran on 2026-12-23 at 08:07 on CPU 11 at revision `350d12c3`, with all 30 parts. The records called the
    baseline `again-alt`, and `record.py` refuses such a name. The order of the arms is drawn from the name, so the records cannot be
    renamed. Both sessions run again with `again_alt`. Nothing else changed: no kernel, limit, table or rule. `test_the_archive_takes_every_name` now asks
    `record.py` about every name before the runs.
