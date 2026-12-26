# Paired measurements with a checked call path

This protocol applies to the [packed converter](row-study-plan.md) and
[linked image filters](ndimage-linked-plan.md). Each plan fixes the
caller, eligible inputs, baselines, evidence for dispatch and units.
Both use [the same sequence of batches](paired_batches.py),
[host checks](activity_check.py), [collector](study_series.py) and
[decision rule](batch_stats.py).

## What is repeated?

An arm is a particular implementation. A block times both arms on the
same input with the same number of calls. A cell is 30 paired blocks for
one workload, pair of arms, core, link order and seed. The two cores,
two link orders and three seeds give **twelve cells per comparison**.
Cells are repeated measurements on one machine. They do not sample
machines or applications.

1. Freeze all sources and inputs at a clean local revision. Run the
   non-timing checks first. On the quiet host use one thread pinned to
   logical CPU 11, then a separate session on 14 of the same Ryzen 9
   9950X. The cores share the last level cache. Reverse both part order
   and cell order inside each part on 14.
2. A part runs in a fresh process. Stage [independent file copies](fresh.py)
   per seed and part. Check the native bindings and run all negative controls applicable
   to the staged implementations. Record a digest of device, inode and change time for
   each copy. No two staged copies in a study may share an identity.
3. Start each cell with a single-call check of both arms. Calibrate from
   one repetition, increasing geometrically until both times reach
   500,000 ns. Keep this count for the rest of the cell. Run one warmup
   pair. Start a fresh sequence of settling pairs. Continue until the
   last two adjacent three-batch medians for
   **each** arm differ by at most 5% of the smaller median. Stop at the
   first such point. Refuse after 120 additional pairs.
4. Shuffle which arm goes first in each measured block, with a generator
   seeded by the input seed and cell key. The order sequence for a cell
   repeats on the other core. Keep every block. The archive includes
   the arm, repetitions, elapsed time, copy and study-specific dispatch
   evidence for **every batch**, including checks, calibration and warmup.
   A wrong output, identity or trace refuses the study.

## Host admission

Apply [the single-thread limits](README.md#host-activity) within each
part. Retain all 32 logical CPU tick deltas in each window. Check that
they reproduce the saved window summaries and reconcile each CPU's totals
with any tail shorter than half a second. A shared final sample leaves
no allowance for residual ticks when the windows cover the session.

Order the parts by the recorded start in nanoseconds plus elapsed monotonic
time. Check that the recorded UTC end second could contain that projected
end or the later clock read within 80 ms. Bound total timed duration by
elapsed time and thread CPU time plus scheduler wait. Bound thread time
by elapsed time and busy ticks on its core. Allow eight accounting ticks
in cross-clock checks. [Synthetic records](test_row_activity.py) include
a case where the totals add up and no assignment of window peaks can
produce those totals.

[The part driver](parts.py) retries only for its measured contention
or load exclusions, or a cumulative CPU tick discrepancy exceeding
[the 80 ms allowance](paired_evidence.py). Retain attempt numbers and
ordered reasons. Limit each part to 20 attempts, each session to a
12-hour scheduling budget. An incomplete series supplies no estimate.
Any other failure or interruption falls under the
[refusal rule](README.md#after-a-refusal). Readers can detect
inconsistent records. They rely on the collector, operating system,
clock and machine for the origin of those records.

## What counts as a gain?

Compute the median of the 30 **paired** baseline / candidate time ratios.
Values above one favor the candidate. Report losses, ties and the
[95% percentile interval](pairs.py) from 10,000 resamples of whole
blocks within that cell. The interval assumes independent blocks.
There is no simultaneous coverage claim.

Calibration observes a single batch. Count how many measured batches fall
below its target in each arm. Compare absolute medians over the first ten
and the last ten blocks of each arm. Flag a cell as **short** if either
30-block median is below 250,000 ns, or **drifting** if either arm's
larger ten-block median exceeds 115% of its smaller one. A steady ratio
can [hide drift in both arms](test_batch_stats.py).

For each comparison retain the range of the twelve medians and the outer
endpoints of the twelve intervals. Report a consistent advantage only
if every lower endpoint exceeds one. Report a consistent loss only if
every upper endpoint is below one. Any short or drifting cell makes the
comparison inconclusive, as does any failure to meet either directional
rule. No pooling, outlier deletion or tuning of thresholds.

Report nanoseconds per call and per unit of input. Also give paired medians
for the first ten blocks, last ten blocks and each order. Only the full
samples decide the comparison. Inspect order, drift, identical-code controls
and absolute times when interpreting the result. The archived rows and
receipts remain available even for an inconclusive comparison.
