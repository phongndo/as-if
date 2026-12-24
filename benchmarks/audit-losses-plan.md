# Two losses that an audit found: plan

Written on 2026-12-24, before the runs.

**Question.** An independent audit timed two of our patches on shapes that their sessions do not contain, and saw them lose:
[correlations in pandas](../docs/pandas-corr.md) with many short columns in front of full ones, and [running sums in NumPy](../docs/accumulate.md) of
`int32` over 100 rows of 32 or 40 strided or reversed columns. These were screens. How large are the losses in sessions?

**What this cannot say.** The cells were chosen because the audit saw a loss there, or beside such a cell to show where the loss ends. So they say
nothing about typical shapes, and no share of losing cells may be quoted as if they did. Both patches stay as they are, with no repair in this record.

## Arms

The arms, the drivers and the placements are those of the two studies, whose plans explain them: [pandas-corr](pandas-corr-plan.md) and
[accumulate](accumulate-plan.md). [`audit_losses.py`](audit_losses.py) only gives their drivers other cells, and they are not changed.

- **corr**: `pass` against `stock`, the module of the pandas 3.1.2 wheel, and against `again`, its source built here.
- **accumulate**: `lanes` against `stock`, NumPy main at `5515fbb2`, and `both` against `register`, the same with open pull request 33591.

**The builds.** Those of accumulate are the files that the study timed, by their hashes. For corr those files are gone, except the wheel's. `algos-again` and `corr-pass`
are a second build of the same sources with the same compiler, and have other hashes. The reader compares the code symbols of
both `corr-pass` with the list in the study's archive: names, addresses and sizes are equal, only read-only data moved. The bytes of the code cannot be compared.
The archive has no such list for `algos-again`. We know that its sources, script and compiler are the same, and not whether its code is.

## Cells

**corr**, Pearson, 12 tables of normal data with one common factor, held one column after the other. The first short column has values only in the last 2% of the rows (at least 5),
each further one in one row more. Every other column misses one row. The short columns come first (`front`), last (`back`) or in random places (`mixed`):

| Rows x columns | Short columns | Why |
|---|---|---|
| 2,520 x 20 | front 17, front 14, mixed 14, back 14 | loss, loss, small loss, none |
| 500 x 40 | front 28, mixed 28 | loss, gain |
| 2,520 x 50 | front 35 | loss |
| 2,520 x 100 | front 70, back 70 | loss, gain |
| 20,000 x 40 | front 28, mixed 28 | loss, gain |
| 100,000 x 20 | front 14 | loss |

**accumulate**, 12 calls `ufunc.accumulate(view, axis=0, dtype=kind, out=out)`. `step2` takes every second column, `back1` all from the last to the first, `back2` every second one from the last on:

| Call | Columns | Why |
|---|---|---|
| `add`, `int32`, 100 x 32 and 100 x 40 | `step2`, `back1`, `back2` | loss, larger against the pull request |
| `add`, `int32`, 1,000 x 32 | `step2` | gain |
| `add`, `int32`, 1,000 x 40 | `step2`, `back2` | gain |
| `add`, `int8`, 400 x 47 | `back1` | gain against main, loss against the pull request |
| `add`, `uint8`, 400 x 33 | `back3` | the same |
| `maximum`, `float16`, 1,000 x 32 | all | hardly a gain, once a small loss |

NumPy adds `int32` in `int64` unless the caller names the type or an output of that type. So only callers who do that meet the loss of `int32`, and the same holds for `int8` and `uint8`.

Input and output of a call start at offsets within a page that are drawn from the call and the seed. They are equal in all arms, because an offset can decide more than the patch, and differ between seeds.

## Protocol

[Paired blocks](README.md), 30 per comparison, two placements of the library, seeds 11, 29 and 47, a fresh copy of each library for each seed, equal outputs in every pair,
one thread, a session on CPU 11 and then one on CPU 14 at one revision. So a comparison has 12 runs. The limits for the host, the memory of the workers and their page faults
are those of the studies.

```sh
python3 -B benchmarks/parts.py .local/results/audit-losses-corr-11 4 -- \
    build/pandas/venv/bin/python -B benchmarks/audit_losses.py corr --cpu 11
python3 -B benchmarks/parts.py .local/results/audit-losses-accumulate-11 2 -- \
    python3 -B benchmarks/audit_losses.py accumulate --cpu 11
```

A part is repeated only if the driver rejects it for its host, and the archive lists the rejection. A part that fails for its page faults or its outputs ends the session, and this page says so.
There is one set of sessions. It is not repeated because of a time or a verdict.

## Decisions

- **A loss** is the rule of both studies: a run loses if its median is below 0.95, and a comparison loses in a session if two of its six runs do. The
  [reader](audit_losses_evidence.py) says `LOSES` if that holds in both sessions, `loses in one session`, or `single run below 0.95`.
- **Every comparison is reported**, with its lowest and highest median, also where the audit was wrong. The pages then quote these numbers and drop those of the screens.
- **The pages name a loss also if it shows in one session only**, and say so. They name single runs below 0.95 as such.
- **Nothing can be won here.** A gain in a cell beside a loss shows where the loss ends and is no claim.
- **If a loss of the audit does not appear**, the page says that the audit saw it and the sessions did not.
- **Expected**, from the audit: the seven `front` tables lose against both baselines, `mixed14` too or in single runs, and the other four do not. The six calls with 100 rows lose against the pull request,
  and lie near 0.95 against main, so there either word can come out. `int8` and `uint8` lose against the pull request only.

## Excluded

Spearman, `cov`, tables held row by row, more short columns at 20,000 rows, other types and widths, other processors and more than one thread. The audit saw losses in row order too.
