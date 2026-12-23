# Correlation in pandas: plan

Written on 2026-12-22, before the runs. Exploratory screens on the same machine guided it
and are not evidence.

**Question.** [`shared_corr.pyx`](pandas/shared_corr.pyx) replaces two functions of pandas,
`nancorr` and `nancorr_spearman`, with versions that take many pairs of columns side by side and
return the same words. How much time does that save in `DataFrame.corr` and `cov`?

## Builds

| Arm | Meaning |
|---|---|
| `stock` | The module `pandas._libs.algos` of the pandas 3.1.2 wheel, unchanged |
| `again` | Its source, built here with GCC 14 and the flags of pandas' release build |
| `pass` | The same with the new functions in place of the old |
| `pass-alt` | The same functions at the end of the module, for another placement |

`build.sh` ends with a stamp: SHA-256 of its sources, of the compiler's version and of the four modules. The driver
refuses to run if any of these files is missing or differs, and each part records the list. The reader ties every timed copy to it.

Plain x86-64, as the wheels are. The rest of pandas and NumPy 2.5.5 come from their wheels.
Only the two functions differ between arms.

**The strongest baseline** with the same words is `stock`. A matrix product is faster on tables
without missing values, and gives other words. It is no arm, because the driver compares
outputs. The [study](../docs/pandas-corr.md) reports it from a screen.

## Workloads

`corr()`, `cov()` and `corr(method="spearman")` on normal data with one common factor. Seven kinds of
missing values: none, the first row (as after `pct_change`), gaps in every 20th column, five start
dates, a start date per column, and 1% or 20% at random. At 100,000 x 5 there is an eighth, `late`: the first row, and the last
row in one column only. [`pandas_corr_cells.py`](pandas_corr_cells.py)
lists the comparisons. Tables go from 3 x 3 to 10,000 x 100, 504 x 500 and 100,000 x 5. 2,520 rows are ten
years of trading days.

Larger tables are left out, because a comparison takes 90 pairs of calls and one call of the old
function takes 0.6 seconds at 2,520 x 500 and 4 seconds for Spearman at 10,000 x 100. The study
reports those from a screen and says so.

## Protocol

[Paired blocks](README.md), 30 per comparison, both placements, three seeds, a fresh copy of every
module for each seed, byte equality of every output, sessions on CPU 11 and then CPU 14 at one
revision. One thread.

A session runs in 26 [parts](parts.py). A part holds the three seeds of whole comparisons in one
placement and takes 20 to 40 seconds. The expected times in `pandas_corr_cells.py` only set where the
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
- **The new functions can only lose** in `corr` at 100,000 x 5 when columns miss different rows (`some`, `dates`, `starts`,
  `gaps1`, `gaps20`, `late`). With fewer than eight columns, `nancorr` then runs its old loop, whose source is unchanged, after
  one test whether all columns miss the same rows. The test stops at the first difference and looks at about a
  thousand rows first. In `late` it has to read the whole table for nothing. An earlier version searched for groups here and lost up
  to 9% in an exploratory session. The rule for these cells is the same as for the others.
- **One control**: `cov` at 2,520 x 100 without missing values, where pandas calls `np.cov` and never the changed
  functions. Both arms then run the same code. The driver proves it with a call counter, for each arm and seed, and records
  the list. The reader refuses a session with another list. A loss in a control is listed and does not block.
- Nothing is excluded after the runs. A different output byte in any run stops the session and refutes the claim.
- The changed functions are compared with the wheel and with `again`, so that the compiler is not counted as a gain.
- One machine and one thread. Nothing is claimed for other CPUs, other compilers or a pandas built for AVX2.
