# Windows along one axis in SciPy: plan

Written on 2026-12-23, before the runs. Exploratory screens on the same machine guided it and
are not evidence. [What they changed](#what-the-screens-changed) is at the end.

**Question.** `scipy.ndimage` has two rank filters. For a one-dimensional array it keeps the window sorted
in two heaps. For any other array it copies and partitions every window, even if the window
extends along one axis only. [`lines.py.in`](rank_lines/lines.py.in) sends such windows to the
first filter, line by line. How much time does that save in `median_filter` and in programs that
call it, with the same bytes in every result?

## Builds

| Arm | Meaning |
|---|---|
| `stock` | `_filters.py` of the SciPy 1.18.1 wheel, unchanged |
| `pass` | The same file with the new function above `_rank_filter` |
| `pass-alt` | The same function at the end of the file, for another placement |

Only Python code differs. Both arms call the same two compiled modules of the wheel, `_nd_image` and `_rank_filter_1d`,
in a fresh copy for each seed and placement. `build.sh` installs the wheels, writes the three files
and ends with a stamp: SHA-256 of its sources, of the three files and of the two modules. The driver refuses to run if one of
them is missing or differs, and each part records the list. The reader ties the timed modules to it. It also compares the
hashes of the sources with the files in its own tree, so another patch than the timed one is refused.

`stock` is also the strongest baseline with the same words. OpenCV and Bottleneck treat the ends of a line in another
way, so they are no arm.

## Workloads

- **Programs**, on made-up data: `librosa.effects.hpss` and `librosa.decompose.hpss` on ten seconds of
  sound at 22,050 Hz (windows of 31 along each axis), and `remove_stripe_based_sorting` of algotom on a sinogram of 900 x 1,024
  (window of 21).
- **Calls** of `median_filter` with a window of 31 on 500 x 500 values, five types, both axes. Windows of 21
  and 101. Other shapes with the window of 31: one line of 10,000 and of 100,000, ten lines of 1,000, and 5,000 lines of 50.
- **Next to the limits.** The new path needs a window of at least 21 elements and an input of at least 1,000. Four small shapes lie just
  inside, two outside, and a window of 20 too.
- **The guard.** The two filters order NaNs and zeros of both signs differently. An array with a NaN or a negative zero
  therefore goes to the old filter, after the new function has read it. In the small shapes and at 500 x 500 one such value stands at the
  very end.
- **Square windows** of 5 x 5 and 3 x 3, which keep the old filter.

[`rank_lines_cells.py`](rank_lines_cells.py) lists the 42 comparisons.

## Protocol

[Paired blocks](README.md), 30 per comparison, both placements, three seeds, byte equality of every output, sessions on CPU 11
and then CPU 14 at one revision. One thread.

A session runs in 18 [parts](parts.py) of at most 35 seconds. A part holds the three seeds of whole comparisons
in one placement. The expected times in `rank_lines_cells.py` only set where the list is cut. All
limits hold for each part by itself. A part is repeated only if the driver rejects it for its host, and the archive lists each such
rejection.

The process has glibc's default limits for memory, as users have.

```sh
benchmarks/rank_lines/build.sh
python3 -B benchmarks/parts.py .local/results/rank-lines-11 18 -- \
    build/rank_lines/venv/bin/python -B benchmarks/rank_lines.py --cpu 11
python3 -B benchmarks/parts.py .local/results/rank-lines-14 18 -- \
    build/rank_lines/venv/bin/python -B benchmarks/rank_lines.py --cpu 14
```

## Decisions

A run is one comparison with one seed, placement and session, so a comparison has 12 runs, six in each session.

- **Primary**: `effects-hpss` and `decompose-hpss` count if the 95% interval of all 12 runs lies above 4,
  `remove-stripe` if it lies above 2. Each is judged alone.
- **A loss** is a median ratio below 0.95. A comparison blocks if at least two of the six runs of one session lose.
  One such run alone is listed as an accident. Every loss is listed in the study.
- **Three ways through the code.** The driver counts the calls of the new function in each comparison: it is never
  reached (`never`), reached and left to the old filter (`declined`), or used (`taken`). It records the list, and the
  reader refuses a session with another one than the plan's.
- **Controls** are the `never` comparisons. Both arms do the same work there, up to one or two comparisons of sizes. A loss
  is listed and does not block.
- **`declined` can only lose**, and blocks like the others. We expect 0.97 to 1.00: inputs of about 1,000 values with
  a NaN at the end are the worst case that we know.
- Nothing is excluded after the runs. A different output byte in any run stops the session and refutes the claim.
- One machine. Several threads are not part of the sessions. The [study](../docs/rank-lines.md) reports them from a screen and
  says so.

## What the screens changed

In the order in which it happened, all before any official session. None of this is evidence.

1. **A limit for the window.** With 1,000 lines of 16 or 24 elements, windows of 3 ran at 0.46 to 0.68 times and windows of 5 at 0.69 to 0.92 times the
   speed of the wheel. One line of 100 broke even at a window of 17 to 19. Hence 21. It gives up 2 to 9 times on large images
   for windows of 9 to 19.
2. **First quiet screen**, limits fixed before it: at least 4 times in both `hpss` calls, 2 times in algotom, at least 0.95 times the total speed with
   eight threads, and nothing below 0.95 in a grid of 440 comparisons. The programs and the threads passed. The grid did not: one line of 16 elements with a window of
   31 ran at 0.93 to 0.94 times. The new function looked for holes in the window before it compared the window with
   the line.
3. **A limit for the input.** Outside the grid, one line of 22 to 33 elements ran at 0.79 to 0.93 times, and one line of 100 with
   a NaN at 0.83 times. Hence the limit of 1,000 elements, chosen before the second screen. Both sizes are now compared before anything else.
4. **Second and last quiet screen**, with the same limits, 114 more comparisons (next to the two sizes, with a NaN or a negative zero, and 1,000 lines of 100,000 values), and the rule that a single one below 0.95 ends
   this work. All 554 passed. The lowest were at 0.98: 1,000 elements with a NaN.
5. **A pilot of this driver** ran 8 of the 18 parts with nine blocks each. The lowest median was 0.978, again 1,000 elements with a NaN.
   It changed nothing.
