# Windows along one axis in SciPy

[Change](../benchmarks/rank_lines/lines.py.in) ·
[Patch for SciPy](../benchmarks/rank_lines/scipy-main.patch) ·
[Tests](../tests/rank_lines.py) ·
[Plan](../benchmarks/rank-lines-plan.md)

**First its limit: the gain shrinks with threads.** SciPy's 1-D filter keeps Python's global lock, and the
old filter for images releases it. So with this change the speed of a process does not grow with its threads. In a screen each thread filtered its own image of
1,000 x 1,000 `float32` values with a window of 31. One thread was 12 times faster than before, and eight threads together 1.5 times.
From about 13 threads the old filter would be ahead. That number is extrapolated, not measured. Several processes are not affected.
To release the lock around the loop in `_rank_filter_1d.cpp` is a separate change in C++ for SciPy.

**Status: the plan is written, and no official session has run yet.** A screen on one machine, which is not
evidence, compared whole calls with the SciPy 1.18.1 wheel, with equal bytes in every result:

| Call | Before | After | Factor, one thread | Factor, eight threads |
|---|---:|---:|---:|---:|
| `librosa.effects.hpss`, 30 seconds of sound | 781 ms | 98 ms | **7.9** | not measured |
| `librosa.decompose.hpss`, its spectrogram | 753 ms | 72 ms | **10.5** | not measured |
| algotom `remove_stripe_based_sorting`, 1,801 x 2,048, window 21 | 884 ms | 260 ms | **3.4** | not measured |
| `median_filter`, 1,000 x 1,000 `float32`, window 31, images a second | 3.6 | 43.9 | **12.2** | 1.52 (27.8 to 42.3) |
| the same with a window of 101 | 1.3 | 35.0 | **26.9** | 3.35 (10.0 to 33.4) |

The last column compares eight threads of the old code with eight of the new, each thread with its own image. Windows under 21
elements and inputs under 1,000 stay as they are.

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

Both filters order the values as doubles, or as `float32` for that type. A rank of a window is then one certain value, and equal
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
give the same result with both. The patch adds tests that compare with the definition: they pad each line, sort each window and pick the rank.

SciPy itself is wrong in two places here, and we count them apart:

- With `reflect` and a window that reaches four lengths beyond the line, the old filter reads outside the line
  ([issue 27351](https://github.com/scipy/scipy/issues/27351)). The new path never has such a window.
- In a broadcast array whose strides are all 0, the old filter takes elements for elements outside the array. The new path is right there, so
  **the bytes differ from the release**. [Issue 22421](https://github.com/scipy/scipy/issues/22421) was the same error in
  `binary_erosion`.

## Limits

- **Losses.** An array with a NaN or a negative zero is copied and read for nothing. In the screen this cost up to 2% of the call at 1,000 elements
  and nothing that we could measure at a million. For smaller inputs and windows two comparisons of sizes remain, up to 1%. The lowest of 554
  comparisons was at 0.98 of the old speed.
- Windows of 9 to 19 elements would gain on large images too. They keep the old filter, because one limit cannot serve them and
  short lines.
- The change copies the array once and holds a second copy for the result. The old filter needs neither.
- The data of the sessions are made up. One machine (Zen 5), Linux, SciPy 1.18.1 from its wheel.
- Algorithms that work on several lines at once are faster still. We tried one of about 340 lines of C++. In a screen it was 1.2 to 3.4 times faster than
  SciPy's 1-D filter in four `hpss` calls, under 2 in three of them, so we left it.
