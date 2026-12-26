# Windows along one axis in SciPy

[Change](../benchmarks/rank_lines/lines.py.in) ·
[Patch for SciPy](../benchmarks/rank_lines/scipy-main.patch) ·
[Tests](../tests/rank_lines.py) ·
[Plan](../benchmarks/rank-lines-plan.md)

SciPy's `median_filter` and its other rank filters can use SciPy's own
1-D filter for dense windows along one axis. The [dispatch](../benchmarks/rank_lines/scipy-main.patch)
requires at least 1,000 input elements and a window length `w` with
`21 ≤ w < line length < 2^31`. The byte comparison assumes ordinary
subnormal handling. It excludes [broadcast inputs with all strides
zero](#tests) and [outputs whose elements overlap](#limits).
The measured audio and tomography calls ran 3 to 10 times as fast in
one thread. The change is Python only.

**Exploratory tests found losses with many threads.** SciPy's 1-D filter keeps Python's global lock, and the old filter for images releases it. So with this change the speed of a process does not
grow with its threads. In exploratory runs on 16 cores, which are not archived, eight threads with an image each still gained, but much less than one. With about as many threads as cores the old filter was
ahead for windows of 21 and 31, and for 21 already with fewer. Programs that give each thread a block of an image are the ones that lose. Several processes are not affected.
To release the lock around the loop in `_rank_filter_1d.cpp` is a separate change in C++, and a proposal to SciPy should contain it.

## Results

Two [sessions](../benchmarks/rank-lines-plan.md) on CPU 11 and CPU 14 of one Ryzen 9 9950X, one thread, SciPy 1.18.1 from its wheel, equal bytes in every output. Each range covers the 12 runs of a comparison:

| Call | Before, ms | After, ms | Times as fast |
| --- | ---: | ---: | ---: |
| `librosa.effects.hpss`, ten seconds of sound | 264–266 | 35.9–37.1 | **7.2–7.4** |
| `librosa.decompose.hpss`, its spectrogram | 253–255 | 25.3–26.5 | **9.6–10.0** |
| algotom `remove_stripe_based_sorting`, 900 x 1,024, window 21 | 195–201 | 56.0–58.4 | **3.4–3.5** |
| `median_filter`, 500 x 500, window 31, five types, both axes | 71.8–76.5 | 6.1–7.2 | 10.1–12.3 |
| the same in `float32`, window 21 | 51.9–52.4 | 5.6–5.7 | 9.2–9.4 |
| the same in `float32`, window 101 | 202–203 | 8.2–8.4 | 24.3–24.8 |

The first three are the primary comparisons, and all three pass their limits of 4, 4 and 2. In 11 comparisons the new function finds a reason to leave the array to the old filter. The lowest of their runs is at 0.976 of
the old speed: 1,000 values with a NaN at the end. At 500 x 500 values the same check costs nothing that shows. No run of the 42 comparisons fell below 0.95.

`python3 -B benchmarks/rank_lines_evidence.py --show` prints every comparison from the [CPU 11](../benchmarks/evidence/rank-lines-11.tar.gz) and
[CPU 14](../benchmarks/evidence/rank-lines-14.tar.gz) archives. The archives list 126 parts that the driver rejected because other work ran on the machine. Those were repeated.

Windows under 21 elements and inputs under 1,000 stay as they are.

## The idea

`scipy.ndimage` has two filters for medians and other ranks. For a one-dimensional array it keeps the window sorted in two heaps
and exchanges one element at each step. For any other array it copies every window and partitions it. That
also holds for a window like `size=(1, 31)`, which is one-dimensional in all but name. Audio programs use such windows
to separate tones from clicks, and tomography uses them to remove stripes.

The change sends these windows to the first filter, line by line. It is Python only, about 45 lines, and uses the
compiled code that SciPy ships. SciPy got the 1-D filter for one-dimensional arrays as a first step
([issue 20026](https://github.com/scipy/scipy/issues/20026), [PR 20543](https://github.com/scipy/scipy/pull/20543)).
We found no proposal for this second step.

## The same bytes

Both filters order the values as doubles, or as `float32` for that type, with the usual handling of subnormal numbers. If a library has told the processor to treat
them as zero, the two filters can differ. A rank of a window is then one certain value, and equal
values have equal bits, with two exceptions:

- **NaN** has no place in the order, so the result depends on the algorithm.
- **Zeros of both signs** are equal and differ in one bit.

So an array with a NaN or a negative zero keeps the old filter. The new function reads the array once to find them. The rest
of the contract is kept by leaving cases out: windows with holes, a window that is not shorter than the line, a fill value other than 0.0,
an output of another type or one that is read-only, and all types but booleans, `float32`, `float64` and integers that fit in
`int64`. Integers go through `double` as before, so large `int64` values are rounded as before.

This is an argument and a test, not a proof.

## Tests

`tests/rank_lines.py` makes random public calls with and without the change. It compares bytes, type, strides, errors, warnings and the
memory around the output. `--defects` plants 18 errors, one at a time, and each must be found. SciPy's own tests of these functions
give the same result with both, but they never reach the new path, because their windows and inputs are too small. An independent audit found that. With the limits lowered they pass too, and also with an error planted in the new function.
So they only show that the other calls are as before. The patch adds tests that compare with the definition: they pad each line, sort each window and pick the rank.

SciPy itself is wrong in two places here, and we count them apart:

- With `reflect` and a window that reaches four lengths beyond the line, the old filter reads outside the line
  ([issue 27351](https://github.com/scipy/scipy/issues/27351)). The new path never has such a window.
- In a broadcast array whose strides are all 0, the old filter takes elements for elements outside the array. The new path is right there, so
  **the bytes differ from the release**. [Issue 22421](https://github.com/scipy/scipy/issues/22421) was the same error in
  `binary_erosion`.

The 1-D filter has two known errors of its own: it ignores holes in the window ([PR 26698](https://github.com/scipy/scipy/pull/26698)) and reads outside an array that
is shorter than the window ([PR 26697](https://github.com/scipy/scipy/pull/26697)). Both repairs were open on 2026-12-24. The new path never has such a window, so it needs neither.

## Limits

- **Losses.** Many threads, [as above](#windows-along-one-axis-in-scipy). An array with a NaN or a negative zero is copied and read for nothing, which costs up to 2.4% at 1,000 elements. For smaller inputs and windows two
  comparisons of sizes remain.
- Windows of 9 to 19 elements would gain on large images too. They keep the old filter, because one limit cannot serve them and
  short lines.
- **An output whose own elements share memory can end with other bytes.** Such an array comes only from tools like `as_strided`. SciPy writes in the order of the array, so the last
  write stays. The patch copies its result with one assignment, and NumPy promises no order for it. Random tests of a later patch that keeps this line showed the difference; the tests here have no such output.
  A patch for SciPy should send these outputs to the old filter.
- The change copies the array once and holds a second copy for the result. The old filter needs neither.
- The data of the sessions are made up. One machine (Zen 5), Linux, SciPy 1.18.1 from its wheel. On an Apple M5 the same comparisons ran once as a screen, which is not archived. The
  programs gained there too, and small arrays with a NaN lost a little more than here.
- Algorithms that work on several lines at once are faster still. We tried one of about 340 lines of C++. In a screen it gained too little over SciPy's 1-D filter in most `hpss` calls,
  so we left it.
