# Blocks of rows in LightGBM's predict: plan

**This plan was not carried out.** The confirming run that had to pass before the first session failed twice, see 10 and 14 [below](#what-the-screens-changed). No official session ran, and none will. The rest is kept as it stood, because the
[study](../docs/lightgbm-predict.md) refers to it. The driver, the list of its comparisons and the reader were written and tested, and are not in this repository, because no session will use them.

Written on 2026-12-23. Exploratory screens on the same machine guided it and are not
evidence. [What they changed](#what-the-screens-changed) is at the end.

**Question.** [`blocks.patch`](lightgbm/blocks.patch) lets LightGBM take up to 128 rows together through each tree, without a branch on the data.
The results have the same bits. How much time does that save in `Booster.predict` and in the C API?

## Builds

| Arm | Meaning |
|---|---|
| `stock` | The library of the LightGBM 4.7.0 wheel, unchanged |
| `again` | Its source, built here with GCC 14 and the flags of the release |
| `pass` | The same with the patch |
| `again-alt`, `pass-alt` | The same objects at other places in memory |
| `twin`, `twin-alt` | Copies of the files of `again` and `again-alt`, to see the noise |

Most objects of LightGBM ask for a multiple of 64 bytes, so modulo 64 their functions have one place only, whatever is linked before them. In the `-alt` libraries everything moves by 2,112 bytes, to another place in
its page, and the old walk by 32 more, to its other place modulo 64. `build.sh` checks that the walks start where they should.

`pass` is compared with `again`, and `pass-alt` with `again-alt`. Both are also compared with `stock`, and `again` with `stock`. As a baseline `again-alt` is
called `again_alt` in the records, because [`record.py`](record.py) allows no hyphen in that name.

[`build.sh`](lightgbm/build.sh) ends with a stamp: SHA-256 of its sources, of the compiler's version, of the list of changed functions, of the libraries, of the models
and of the rows. The driver refuses to run if any of these files is missing or differs, and each part records the list. The reader ties every timed copy to it.

Plain x86-64, as the wheel is. The wheel's library names GCC 12.2.1. `build.sh` uses GCC 14.4.0. So `stock` and `again` have the same source and are
still two different programs.

**Two baselines.** `again` is the same source, compiler and flags without the change, so it says what the change does. `stock` is what
users have. Every ratio against either is published.

lleaves compiles a model to machine code and is faster than the patch on models with 31 leaves. It is no arm, because it has to compile each model first, and
its results are equal only with a setting that is not its default. The [study](../docs/lightgbm-predict.md) starts with that comparison, from a screen.

## Workloads

[`models.py`](lightgbm/models.py) trains fourteen models with the wheel, always the same ones ([`models.sha256`](lightgbm/models.sha256)). The driver has 106 comparisons. A name such as `100x31` means 100 trees with up to 31 leaves. No model has seen the rows that it predicts.

- **Real data**: forest cover types (54 columns) with 100 and 500 trees of 31 and 255 leaves, with 100 trees for each of 7 classes, with two columns as categories, and as a
  random forest of 4,095 leaves. California housing (8 columns), 300 trees of 31 leaves.
- **Synthetic data**: 30 columns with 5% of the values missing, 500 trees of 63 leaves. 200, 1,000 and 2,000 columns, 200 trees of 63 leaves.
- **Weak cases**: cover types with 20 trees of 31 leaves and with 100 trees of 4 leaves.
- `predict` on 1,000 to 8,000 rows with one thread, and on 5,000 to 100,000 rows with 8.
- For cover types with 100 trees of 31 leaves also `float32`, column order, CSR and CSC tables, raw scores and leaf numbers.
- **Few rows**, where the patch could lose: the C function `LGBM_BoosterPredictForMat` on 1 to 100 rows with one thread and on 1 to 1,000 with 8, always other rows. Python's
  own work in `Booster.predict` would hide a loss there. The patch needs 32 rows for each thread, and 4,800 rows for each thread times trees. So every model with such cells has one just below its limit and one
  at it: 31 and 32 rows for each thread with 200 and 500 trees, 47 and 48 with 100, 239 and 240 with 20. A cell at 66 rows of 1,000 columns makes two blocks of 33.
- **The variety of the rows is a dimension for the small model.** A processor can learn the branches of 20 trees for 1,000 rows, but not for 16,000. So the two cells at its limit, for one thread and for 8, are there twice: `calls` with about
  1,024 different rows (1,920 at the limit with 8 threads, which is one call) and `varied` with about 16,384. A loss in either blocks.
- **What keeps the old code**: early stopping, contributions, the model with 2,000 columns, and the C function for a single row.

## Protocol

[Paired blocks](README.md), 30 per comparison, both placements, three seeds, a fresh copy of every
library for each seed, byte equality of every output, sessions on CPU 11 and then CPU 14 at one revision. The seed chooses the rows and the order in which
the process reads the libraries and their copies of a model, because that order decides where a model lies in memory. In three of the six runs of a session the old code is read before the new, in three after it.
A process of a user has one order only, so the reader lists the calls with few rows by what was read first. The library that a process reads first is 4 to 10% slower with one thread, whichever it is, the wheel too.
So every order begins with `trap`, which is not timed.

**One array for the answers.** LightGBM adds each tree directly to the array of the caller. With 8 rows and 8 threads all threads write to one or two cache lines, and where the array begins in its line changes the time of the
unchanged code by 15 to 26%. So in the calls with few rows all arms write to the same array. With 8 threads the blocks take the offsets 0 and 32 bytes in turn, the worst and the best place for the unchanged code. With one thread
they take all eight. The median over the offsets is judged. Both arms of a block have the same offset, the record holds it, and the reader refuses anything else. All arms read the same input. In the `predict` cells Python
makes the array for the answers, as it does for a user.

**A copy as a measure.** The calls with few rows also compare `again` with `twin` and `again-alt` with `twin-alt`: two copies of the same file, at the same place in a page. That is the noise of the cell. It excuses no loss. A cell whose copies lose
twice in six runs measures nothing. If the last rehearsal before the first session shows such a cell, its samples get longer. After that nothing changes.

With 8 threads the calls run in a process of its own on CPUs 0 to 7, the cores of one L3 cache. The driver waits on CPU 11 or 14, and
the load limits of [`trial.py`](trial.py) for such a team hold.

A session runs in 43 [parts](parts.py). A part holds the three seeds of whole comparisons with all pairs of arms and takes
about 10 to 35 seconds. The expected times of the comparisons only set where the
list is cut. All limits hold for each part by itself. A part is repeated only if the driver rejects it for its
host, and the archive lists each such rejection.

## Decisions

A run is one comparison with one seed, placement and session, so a comparison has 12 runs. `again` against `stock` has 6.

- **Primary**: `predict` with one thread for `covtype-100x31`, `covtype-500x255` and `california-300x31`, and with 8 threads for `covtype-500x31`. A gain counts if the 95% interval of
  all 12 runs lies above 1.5, against `again` and against `stock`. Each is judged alone.
- **A loss** is a median ratio below 0.95. A comparison blocks if at least two of the six runs of one session
  lose. One such run alone is listed as an accident. The [plan of LinRec](lin-rec-plan.md#what-changed-after-the-first-sessions)
  says why. Every loss is listed in the study.
- **One exception, for the wheel only.** A loss against `stock` does not block if `again` against `stock` is itself below 0.97 for the same comparison in
  the same session (median of its three runs). Then LightGBM's own unchanged source is slower in this build. A loss against `again` always blocks.
- **Few rows can block.** Below the limits the patch adds a few comparisons of sizes to five functions of the C API and then calls LightGBM's own code. [`changed.py`](lightgbm/changed.py)
  compares the machine code of all functions and tables of both builds and lists those that differ. The reader names the 13 old functions that may be in the list, and the old walk is not
  among them. But the call as a whole is not the same code, so such cells are ordinary comparisons. No gain is expected, and a loss blocks.
- **Controls**: only the two cells of `LGBM_BoosterPredictForMatSingleRowFast`. It is not in the list either, and neither is the walk that it calls. A loss there is listed and does not block.
- The library `trap` is `pass` with an error at the start of the new code. Before it times a cell, the driver runs it once with `trap`. It stops if the new code runs where the limits forbid it, or does not
  run where they allow it.
- Nothing is excluded after the runs. A different output byte in any run stops the session and refutes the claim.
- One machine. Nothing is claimed for other CPUs, other compilers or a LightGBM built for AVX2.

**Expected**: 2.5 to 6 times for numeric models with one thread, less with categories, because those nodes keep LightGBM's own decision function. At least 1.05 at the limits, whatever the variety of the rows. About 1.0 below them
and for 2,000 columns.

## What the screens changed

In the order in which it happened, all before any official session. None of this is evidence, and none of these numbers may be quoted as a result.

1. **Small blocks lost.** The first forms used blocks from 4 rows on and looked for the missing types of each tree with a slow scan. Calls with 4 and 10 rows took up to 69% longer than LightGBM's.
2. **The test inside the loop.** Testing each node's type during the walk removed the scan, and `covtype-100x31` fell from 2.9 to 2.5 times. So the scan came back as a plain OR over
   bytes, which the compiler vectorises, and blocks start at 16 rows for each thread.
3. **Few rows with 8 threads.** At 30 rows, where LightGBM's own walk runs, three models had 0.92, 0.94 and 0.95 times the speed of the unchanged build in one screen. The patch had added members to a class whose
   functions make the calls, and so changed their machine code by an instruction or two. Whether that was the cause is not known.
4. **So the new code moved to a file of its own.** The old walk is not touched any more, and one comparison of sizes chooses before it. The rows that are left over at the end of a share no longer take
   the old walk: a share is cut into blocks of about the same size.
5. **The new file lost half of the gain at first.** With 8 threads `covtype-100x31` ran at 1.4 times instead of 2.9, and `covtype-500x31` at 2.0 instead of 3.1. GCC 14.4 had made a jump of the comparison in one copy of the loop.
   The walk now takes the child by an index, and [`jumps.py`](lightgbm/jumps.py) stops the build when a choice of the walk is a jump again.
6. **One thread for reading models.** All parts with one thread stopped, because LightGBM reads a model with all its threads and they shared one CPU. The driver now gives it one.
7. **A loss at 8 rows, and three explanations.** `covtype-100x31-calls-8-t8`, where LightGBM's own walk runs, had 0.84, 0.84 and 0.86 times the speed at one of the two placements, and 1.01 to 1.02 at the other. By the rule above that blocks.
   Our first guess was the order in which the libraries were read. The seed now chooses it, and the loss stayed: 0.85 with the old code read first and 0.87 with the new.
   Then we tested whether the processor knew the 512 rows by heart, and whether the functions lay at bad addresses. With 100 trees and one thread 512, 4,096 and 16,384 rows gave the same ratios. With 8 threads only 512 were measured, because the host was
   busy. For smaller models the number of rows does matter, see 10. With all functions of the call at equal addresses the ratio still went from 0.89 to 1.17, and the same code against itself from 0.87 to 1.15.
   The third explanation was the array for the answers, since each arm had its own. We fixed three predictions before that run. Two held: the offset in the cache line changed the unchanged code by 26% (512 rows) and 15% (16,384), and at equal
   offsets the ratio was 0.998 to 1.010 at all eight. One failed: with one thread the offsets differed by 3.9%, not by less than 3%. So the loss was an error of the driver. All arms now share the array, and the cell can still block.
8. **The limit went from 16 rows to 32.** With one thread and 16 rows, exactly at the old limit, `covtype-100x31` had 0.88 to 0.94 times the speed in 18 of 18 runs. Each tree costs a block some time that does not depend on its rows.
   The rule is now that no block has fewer than 32 rows. That has two halves: 32 rows for each thread, and at most 1,024 columns instead of 4,096, because wider models have blocks of fewer than 64 rows, and a larger share could then be cut into blocks of fewer than 32.
   In the run that decided it the weakest of six models, 20 trees of 31 leaves, gained 1.16 and 1.18 times at 32 rows with one thread, and 1.09 and 1.10 at 256 rows with 8.
   At 192 rows, below the limit, it had 0.93 and 0.95.
9. **New cells after that**: the two weakest models of that run, and 2,000 columns.
10. **The confirming run failed.** It used other seeds and had its rule before it began: at least 1.05 at the limit and just above. 20 trees of 31 leaves with 8 threads had 0.93 and 0.94 times the speed at 256 and 264 rows, and 1.015 and 1.048 with one thread. Below the limit 100 trees of 31 leaves with 64 rows and 8 threads had two of six runs below 0.95. All other models gained at
    least 1.33 times there. The run before had measured 16,384 different rows, this one 1,024. For these the processor had learned the branches of the small model, and the old walk took 46 ns for a row instead of 53.
11. **A last version, with a rule that left nothing to choose.** The form was fixed before the measurement: at least 32 rows for each thread, and rows for each thread times trees at least T. T is twice the smallest product from which on every cell of a grid
    gains 1.05 times. The grid had 1, 5, 10, 20 and 50 trees, 32, 48, 64 and 128 rows for each thread, 1 and 8 threads, and 1,024 and 16,384 different rows at both places in memory, three seeds each. A cell counts with its worst median. The smallest product was 2,400, so T is 4,800.
    The five cells below 1.05 had 32 or 48 rows for each thread: 0.87 at worst, with 20 trees, 8 threads and 1,024 different rows.
12. **The reason for that form was wrong.** We had thought that few trees gain least, because a call has a fixed cost. A single tree gained 1.33 to 1.45 times at 32 rows. A limit of 64 rows for each thread, without the trees, would have fitted the grid better:
    every cell there gained at least 1.15. We saw that after the measurement and did not take it.
13. **Two copies of one file.** The noise had been measured by `again` against `again-alt`, whose old walk starts at another place in its cache line. So it showed the place and not the noise. The twins replace it.
14. **The last confirming run failed too.** Its rule was written before the grid ran: at least 1.05 in every cell at the limits and just above, and no two of six runs below 0.95 just under them. It took 7, 15, 35, 100 and 150 trees on cover types and on California housing, other seeds, and two copies of one file as the noise. The new walk gained at least 1.08 times in every valid cell, and cover types passed. But with 15 trees of California housing, 319 rows for each of 8 threads and the old walk in both libraries, four of twelve runs were below 0.95, and three of twelve for the copies. The [rule](#protocol) would have allowed one more run with longer samples. We did not make it.
    The [study](../docs/lightgbm-predict.md#what-the-last-run-measured) has the numbers and two errors of that run.
    So the package ended here, as it had been agreed before.