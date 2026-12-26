# Ranking metrics in scikit-learn

In the 100-row random-forest test, `permutation_importance` scored
with `label_ranking_average_precision_score` ran about twice as fast
and returned the same bits. The target is compatibility with scikit-learn
1.10.0. The patch preserves [known errors](#limits) with integer
negation and with half-precision scores under SciPy 1.18.
Four ranking metrics of scikit-learn run a Python loop
over the samples, and each turn of it calls NumPy or SciPy several times for a handful of scores. The patch does the same work on blocks of rows.

| Whole program, with the fitting inside, 10 labels | Times as fast |
|---|---:|
| `permutation_importance`, forest of 100 trees, scikit-learn's defaults, 100 rows | 2.00 to 2.02 |
| Favourable case: `permutation_importance` of a linear model, 1 repeat, 500 rows | 24.9 to 26.1 |
| Favourable case: `GridSearchCV` over the depth of one tree with `ndcg_score`, 900 rows | 3.13 to 3.17 |

The gain depends on how often a fitted model is scored. A search fits for each score, so with a costly model almost nothing is left of it. That is what a screen of the same search with forests of 100 trees showed.

The metrics alone, for 10,000 rows of 10 labels with ties, are 63 to 66 times as fast for `label_ranking_average_precision_score`, 26 for `dcg_score`, 23 for `ndcg_score` and 19 to 20 for `label_ranking_loss`. For 1,000 rows of 100 labels it is 13, 4, 4 and 3 times, and for 1 to 7 rows nothing changes.

**A user can have most of this today**, if they call a metric themselves and not through `scoring=`. With up to about 20 labels, [a few lines of NumPy](../benchmarks/sklearn_ranking/today.py) are as fast as the patch or faster, partly because they check nothing. On small tables they were up to many times faster than the patch in a screen that the plan does not repeat.
The patch is faster from about 100 labels on. Those lines have limits: for the two gain metrics they are right only if no row has equal scores, and trees, votes and rounded ratings give many. For the average precision, the last bits can differ from 8 labels on.

**Status: accepted by its [plan](../benchmarks/sklearn-ranking-plan.md).** Two official sessions on 2026-12-23 and shortly after midnight, at revision `8a08760c`, on one machine and one thread. The numbers above are the lowest and highest median of their runs. Nothing was sent to scikit-learn.

[Patch](../benchmarks/sklearn_ranking/ranking.patch) ·
[Proof](../AsIf/Optimizations/BlockRanking.lean) ·
[Tests](../tests/sklearn_ranking.py) ·
[Plan](../benchmarks/sklearn-ranking-plan.md)

## Results

924 runs of 30 paired blocks each, 77 comparisons, CPU 11 and then CPU 14, equal bytes in every pair, no part repeated. scikit-learn 1.10.0 against the same version with the patch, tables with ties:

| Rows x labels | Average precision | `ndcg_score` | `dcg_score` | Ranking loss |
|---|---:|---:|---:|---:|
| 10,000 x 10 | 62.6 to 66.5 | 22.7 to 22.9 | 26.0 to 26.5 | 19.3 to 19.9 |
| 1,000 x 100 | 12.6 to 12.8 | 3.86 to 3.89 | 4.23 to 4.31 | 3.09 to 3.16 |
| 20 x 10 | 3.95 to 4.10 | 1.91 to 1.94 | 1.96 to 1.99 | 1.59 to 1.61 |
| 8 x 10 | 2.19 to 2.22 | 1.25 to 1.27 | 1.26 to 1.28 | 1.12 to 1.14 |
| 5 x 10 | 0.99 to 1.00 | 1.00 | 0.99 to 1.00 | 1.00 to 1.01 |
| 1 x 10 | 0.99 to 1.00 | 0.99 to 1.01 | 1.00 | 0.99 to 1.02 |

**Where it is slower than scikit-learn.** If a gain overflows, the old loop computes everything again: `dcg_score` ran at 0.97 of its speed for 1,000 x 10 and at 0.79 to 0.80 for 8 x 10, and `ndcg_score` at 0.66 to 0.67 for 20 x 5,000. The plan expected these two losses.
With 8 rows of which none or one has something to rank, the average precision ran at 0.97 to 0.99. No other run was below 0.98. `python3 -B benchmarks/sklearn_ranking_evidence.py` replays the verdict, `--show` prints every comparison.

## What changes

The patch changes one file, `sklearn/metrics/_ranking.py`. That of release 1.10.0 and that of main at `7f59323fe242` are the same file, with the SHA-256 `429b02c56965baa557ce14692df3e01cfa74aa5f726f6a58b90595577e2a4c7f`.

- **`label_ranking_average_precision_score`** called `rankdata` twice per row. Now one sort per block of rows gives all ranks, and one cumulative sum counts the relevant labels above each.
- **`dcg_score` and `ndcg_score`** called `np.unique` for each row to average the gains of equal scores. Now the ranks name the groups of ties of a whole block.
- **`label_ranking_loss`** uses the same two steps, up to 256 labels. Its loop is cheap for each row, so with more labels the sort is all that counts and nothing is gained.

A block has at most 32,768 scores, so the temporary arrays for the scores do not grow with the number of rows. A few numbers are kept for each row.

**The old loop still runs** for fewer than 8 rows, where the arrays cost more than they save. For the average precision it also runs if fewer than 3 rows have something to rank, that is, some and not all labels relevant. And it runs in these cases, where the result or a warning could differ:

- More labels than NumPy's buffer has values (8,192 unless a user changes it). NumPy before 2.3 adds a longer row in pieces of that size, and a sum of half precision still does so.
- More than 2,047 labels in `label_ranking_average_precision_score`, or as many stored entries in a row, or more of them than NumPy's buffer has values. A sparse table can store a label twice. SciPy 1.18 ranks in the type of the scores. In half precision it computes 2,048 + 1 - 1 for the highest rank of 2,048 labels, and gets 2,047.
- A gain that is not finite. Sums of huge gains can overflow, and then the old loop computes everything again and gives its warnings. Such a table takes longer than before: 3% at 1,000 x 10, 24 to 27% at 8 x 10, and 50 to 52% for `ndcg_score` with 20 rows of 5,000 labels. In an exploratory run of an audit 1,000 x 100 lost clearly more than 1,000 x 10.
- The two gain metrics, if the caller asked NumPy to report underflows (`np.errstate(under="warn")` or `"raise"`). NumPy ignores them by default.

## Equal bits

Sums are the difficulty, because the order of the additions decides the last bits:

- `np.sum` adds a row to zero, and `np.add.reduceat` adds it to its first value. A zero in front of each row makes them agree.
- The average over ties adds the gains in the order of the labels. `np.add.at` keeps it.
- The type of a rank differs between versions of SciPy, and the average of a row has that type. The patch asks SciPy for it.

`tests/sklearn_ranking.py` compares the type and the bytes of results, all warnings, and exceptions with their text, on random calls: dense and sparse labels, 13 types of scores, ties everywhere, nowhere and in single rows,
weights, both signs of zero, sparse arrays with stored zeros and repeated labels, shapes that do not fit, gains that overflow, and small buffers. It runs with NumPy 2.5.5 and SciPy 1.18.1, and with the oldest that this scikit-learn allows, 1.26.3 and 1.12.0.
`--defects` first demands that the patch itself shows no difference. Then it plants 33 errors, one at a time, and each must be found with the versions where it can show.

**An independent audit** compared calls with each of two pairs of versions, NumPy 2.5.5 with SciPy 1.18.1 and NumPy 1.26.3 with SciPy 1.12.0, among them block edges, exact counts of relevant labels, other memory layouts, sparse arrays built by hand and small NumPy buffers. No value, type or warning differed, at revision `d1988dc7`. Since then two conditions have changed, for tables with few ranked rows and for rows that store labels more than once. For the second the audit found by reading that the last bits could differ, and the test confirmed it with the newest and with the oldest versions. Those tables are in the test now.
Those calls ran with NumPy's own settings. With underflows reported, many calls of an earlier revision differed, all in the gain metrics and never in a value: mostly in the number of warnings, and in some the text of the `FloatingPointError` named "divide" where the release names "multiply". Now the old loop runs there, the audit found no difference in such calls or with many other settings, and the test draws one of eleven settings for each call, four of which report underflows.
It also found that an earlier form of the patch did work for the whole table in every block. That is repaired. The arrays that the NumPy calls take in now have the same number of elements a row in all sizes that we counted.

**Memory** asked for beyond the arguments, found by the audit and [counted](../benchmarks/evidence/memory-peaks.json) by [`memory_peaks.py`](../benchmarks/memory_peaks.py): 20.7 MiB instead of 18.3 for the average precision of 20,000 x 100, the same as before for the ranking loss, and 1.6 MiB instead of 0.2 for the gains of 2,000 x 2,047. These are scores that all differ, equal ones need less.

A wrong rank in half precision hides well, because the average of a row and the average of the rows are in half precision too. The first version of the patch had one, at exactly 2,048 labels, and the test missed the planted error of that kind.
Weights and a single relevant label at the highest rank bring it out, so the test now has such calls for many numbers of labels.

These are samples. **What is proved**, in [BlockRanking.lean](../AsIf/Optimizations/BlockRanking.lean) from the same audit: the ranks for all ties, and for blocks of any size that every row gets what the old loop gives it (`precision_blocks`, `loss_blocks`, `dcg_blocks`).
That is a model of the ranks, gains and sums, written by reading `ranking.patch` and the old loops. No machine code and no Python is verified.
It takes as given that `np.argsort` sorts, that `np.sum` of a row and `np.add.reduceat` of the row with a zero in front add up alike, that `x / 1 = x` and that `d - 0 = d` for the first discount. Types and their conversions, warnings, weights and the choice between the loop and the blocks are not in it.

## What else there is

- **[Draft pull request 34520](https://github.com/scikit-learn/scikit-learn/pull/34520)** (open on 2026-12-23) moves the two gain metrics to the array API. It keeps a Python call for each row. In the screen it took clearly longer than main for up to 100 labels and was faster for 1,000. In the sessions this patch was 22 to 25 times as fast as the draft for 1,000 x 10 and 4.5 to 4.8 times for 1,000 x 100.
- **A user's own lines**, against the patch, both on one thread. Above 1 the patch is faster. In a screen the lines for the average precision were also clearly faster than the patch at 10,000 x 10, and slower at 1,000 x 100. Their last bits can differ there.

| Metric and table | Time of the user's lines / time of the patch | Same bits as scikit-learn |
|---|---:|---|
| average precision, 1,000 x 5 | 0.39 to 0.40 | yes |
| `ndcg_score`, 1,000 x 10 without ties | 0.29 | yes |
| loss, 1,000 x 10 | 0.35 to 0.36 | yes |
| loss, 1,000 x 100 | 1.80 to 1.92 | yes |
| `ndcg_score` with ties | | no, a wrong result |

## On Arm, a screen

One run on an Apple M5 Pro on 2026-12-23, three tables for each comparison, seven pairs (three for whole programs), with an earlier version of the patch.
The host was not quiet and nothing checked it. [The output](../benchmarks/evidence/arm-screens.json) is kept. The tests above pass
there with the newest and the oldest NumPy and SciPy, and every timed answer had the bytes of stock scikit-learn.

| Call | Speed over scikit-learn |
|---|---|
| Average precision, 10,000 rows of 10 labels | 58.6 to 60.4 |
| `dcg`, `ndcg` and ranking loss, the same size | 15.1 to 25.3 |
| 8 rows of 10 labels | 1.1 to 2.3 |
| `permutation_importance` of a forest, 100 rows | 2.0 |
| `GridSearchCV` with trees, 900 rows | 3.1 to 3.2 |
| `dcg` with sums that overflow | 0.96 to 0.98 |

Against scikit-learn nothing was below 0.96. A user's own lines without checks are faster at 5 and 10 labels, 2.4 to 3.0 times, as on x86-64.

## Limits

- With 1 to 7 rows nothing is gained. With 1,000 labels the two gain metrics and the average precision profit less than with 100, in a screen.
- **The patch keeps a fault of scikit-learn 1.10.0 with SciPy 1.18.** `label_ranking_average_precision_score` then ranks half-precision scores in half precision and also adds up the rows in it. The sum stops growing at 2,048, and more than 65,504 rows count as infinitely many.
  Without weights and for 100,000 random rows of 10 labels it returns 0.0 for `float16` scores and 0.481 for the same scores as `float64`. With SciPy 1.16.0 and 1.12.0 both give 0.481. To repeat it:

```python
import numpy as np
from sklearn.metrics import label_ranking_average_precision_score as lrap

g = np.random.default_rng(1)
score = np.round(g.random((100_000, 10)) * 1024) / 1024  # exact in float16
true = (g.random(score.shape) < 0.3).astype(int)
true[:, 0], true[:, 1] = 1, 0
print(lrap(true, score), lrap(true, score.astype("f2")))
```

  scikit-learn's [issue 35754](https://github.com/scikit-learn/scikit-learn/issues/35754) reports this kind of fault for other metrics and does not name this one (read on 2026-12-23).
- **The patch also keeps a fault with integer scores.** The metrics negate the scores, which wraps around for unsigned types and for the smallest signed value, so the order is wrong. This is [issue 35738](https://github.com/scikit-learn/scikit-learn/issues/35738), open on 2026-12-23. A fix there changes the lines that the patch changes, and the patch must then be made and tested again.

- `coverage_error` has no loop, and nothing changes there.
- NaN and infinity reach only the private function `_dcg_sample_scores`. The public ones refuse them.
- One machine, one thread and one version of scikit-learn. For other CPUs there is only [a screen on Arm](#on-arm-a-screen).
