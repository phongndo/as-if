# Ranking metrics in scikit-learn: plan

Written on 2026-12-23, before the runs. Exploratory screens on the same machine guided it and are not evidence.
[What they changed](#what-the-screens-changed) is at the end.

**Question.** `label_ranking_average_precision_score`, `dcg_score`, `ndcg_score` and `label_ranking_loss` run a Python loop over the samples. [`ranking.patch`](sklearn_ranking/ranking.patch) does the same work on blocks of rows. How much time does that save?

## Arms

| Arm | What runs |
|---|---|
| `stock` | `sklearn/metrics/_ranking.py` of release 1.10.0, which equals that of main at `7f59323fe242` |
| `pass` | the same file with the patch |
| `repeat` | `pass` again, in other processes |
| `user` | [`today.py`](sklearn_ranking/today.py): what a user can write today with the same bits, for four comparisons |
| `draft` | the functions of draft pull request 34520 in the release's file, for four comparisons |

Nothing is compiled. All arms use the same NumPy, SciPy and scikit-learn from their wheels, so there are no two places of a loop to compare. `repeat` takes the place of the second placement in the other plans:
where objects lie in memory differs from process to process. The driver records the SHA-256 of the three files and of what made them.
Both arms of a comparison run in one process on the same input arrays, whose places in a page the driver records. They make the same number of calls before the first block, and no result is kept from one block to the next.

`user` checks no input and takes no weights, and for the gains it is right only without ties. A loss against it is listed and does not block.

## Workloads

- **Primary size**: 10,000 rows of 10 labels, all four metrics.
- **Few rows**: 1, 2, 5, 8 and 20 rows of 10 labels, and 1, 5, 8 and 20 rows of 100. Below 8 rows the old loop runs, after a test.
- **More labels**: 1,000 rows of 100, and both sides of the limits of 2,047 and 256 labels.
- **Kinds of data**: ties as from a forest of 10 or 100 trees that vote, no ties, a tie in one row, single precision, sparse labels, rows without a relevant label, weights, and `k=10`.
- **Expected losses**: gains so large that every row overflows, at 1,000 x 10, 8 x 10 and 20 x 5,000. Then the new code runs first and the old loop after it.
- **Rows that are not ranked**, because all or none of their labels are relevant: 8 rows with 0, 1 and 3 others. The array code runs from 3 ranked rows on.
- **Whole programs**, with the fitting inside. `permutation_importance` of a forest of 100 trees, with scikit-learn's defaults, on 100 rows. The favourable cases: the same with a linear model on 500 rows, and `GridSearchCV` over the depth of a single tree on 900.
  `GridSearchCV` with forests is not here. It fits 1,000 trees for each call, so three seeds do not fit into a part at any number of rows. A screen measured it.
- **Control**: `coverage_error`, which the patch does not touch.

[`sklearn_ranking_cells.py`](sklearn_ranking_cells.py) lists them. For each, the driver checks whether the new functions or the old loop ran.

## Protocol

[Paired blocks](README.md), 30 per comparison, three seeds, byte equality of the result, sessions on CPU 11 and then CPU 14 at one revision. One thread. A session runs in 10 [parts](parts.py)
of about 45 seconds or less. A part is repeated only if the driver rejects it for its host, and the archive lists each such rejection.

## Decisions

A run is one comparison with one seed, arm and session, so a comparison has 12 runs.

- **Primary**: `label_ranking_average_precision_score` and `ndcg_score` at 10,000 x 10 with ties. A gain counts if the 95% interval of all 12 runs lies above 5. `permutation_importance` with the forest on 100 rows, where it must lie above 1.5. Each is judged alone.
- **A loss** is a median ratio below 0.95. A comparison with `stock` or `draft` blocks if at least two of the six runs of one session lose. One such run alone is listed as an accident.
  Losses in the control, against `user`, and in the comparisons that overflow are listed and do not block.
- One machine and one thread. Nothing is claimed for other CPUs.

**A gate before all this**, set before any whole program was timed: `permutation_importance` with the forest and the defaults must gain 1.5 times on 500 rows and on the 100 rows that the official sessions use, or the patch does not enter this repository.
It gained 3.39 to 3.51 and 2.03 to 2.05 times, in three runs each.

## What the screens changed

1. **The ranking.** The first version called `rankdata(axis=1)`. With the oldest SciPy that is a loop over the rows again, and the loss became slower at every size. Now one sort ranks a block.
2. **Long rows.** A check with the oldest NumPy found other last bits for 9,000 labels: `np.sum` adds longer rows in pieces of its buffer there. Such rows keep the old loop.
3. **Overflow.** Huge gains gave the same values, but a warning with another text. Such tables now go through the old loop as well, and one comparison measures what that costs.
4. **The limits for few rows and for the loss** (8 rows, 256 labels) stayed. In the last screen no comparison lost in any of six runs. The smallest gain with the new code was 1.00 to 1.03, the loss at 8 x 256.
5. **Whole programs.** The first two had the cheapest models there are, which favours the metric. Counts of instructions with forests in their place showed it, so the forest became the gate.
6. **Users' lines.** They turned out faster than the patch for few labels. So the study says that first.
7. **A square.** This came after the plan, from an independent audit, and before any session. Two of the metrics computed the number of relevant labels of **all** rows again for each block. That cost
   would grow with the square of the number of rows, and the largest table here has only a few blocks, so no comparison would have shown it. Now each block computes them for its own rows, and the test checks that the memory
   for a block does not depend on the table. Comparisons, limits and rules did not change.
8. **Underflows.** From the same audit, and before any session. If the caller asks NumPy to warn or raise when a result underflows, the gain metrics could name another operation than the release. One more test, `np.geterr()`, sends those calls to
   the old loop. Our test had only used NumPy's own settings. It now uses five others and gains that underflow, and plants one more error. Comparisons, limits and rules did not change.
9. **One ranked row.** From the same audit, and before any session. The limit of 8 rows counted all rows of a table, but the average precision ranks only those with some and not all labels relevant. For 8 rows of which one is ranked the patch took
   about 11% longer than the release, and no comparison had such a table. Now it takes the array code from 3 ranked rows on, and finds them with cheaper functions. In exploratory runs of the audit the ratio went from 0.88 to 0.97 with one ranked row and from 0.95 to 0.96
   with none, and stayed at 1.30 with three. Three comparisons are new, and two more for tables that overflow, since that loss is larger for few rows and for many labels. The seeds, the limits for a loss and what blocks did not change, but three comparisons
   may now lose because of overflow, not one.
   **A risk that we accept**: the comparison with no ranked row is a real loss of about 4%, and the limit is 0.95. The audit put the chance that noise alone makes it block at about 1 in 8, a rough estimate from one rehearsal. If it blocks, it blocks.
10. **Labels stored more than once.** From the audit, and before any session. The limit of 2,047 labels has to hold for the stored entries of a row, and a sparse table can store a label again. On such tables 2 calls of the new test differed in the last bits with the newest versions and 27 with
   the oldest. Now a table with a longer row stays with the old loop. No comparison has such a table.
11. **The reader** compares the six committed files and the versions of the packages with those of the sessions. It took sessions of another patch or of older packages, as long as both had the same.
