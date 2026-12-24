# Lines side by side in scipy.ndimage: plan

Written on 2026-12-23, before the runs. Exploratory screens on the same machine guided it and are not
evidence. [What they changed](#what-the-screens-changed) and the [last screen](#the-screen-behind-the-limits) are at the end.

**Question.** [`lines.patch`](scipy_ndimage/lines.patch) lets three functions of `scipy.ndimage` work on 16 lines
at a time: `correlate1d` (and with it `gaussian_filter`), `uniform_filter1d` and the spline prefilter. They return
the same words, apart from which of two NaNs is kept. How much time does that save?

## Builds

| Arm | Meaning |
|---|---|
| `stock` | The module `scipy.ndimage._nd_image` of the SciPy 1.18.1 wheel, unchanged |
| `again` | Its source, built here with GCC 14 and the flags of SciPy's release build |
| `pass` | The same with the patch |
| `pass-alt` | The objects of `pass`, linked behind another function, for another placement |

[`build.sh`](scipy_ndimage/build.sh) ends with a stamp: SHA-256 of its sources, of the compiler's version, of the list of unchanged
functions and of the four modules. The driver refuses to run if any of these files is missing or differs, and each part
records the list. The reader ties every timed copy to it.

Plain x86-64, as the wheels are. The rest of SciPy, NumPy 2.5.5 and scikit-image 0.26.0 come from their wheels.
The wheel's module names GCC 14.2.1. `build.sh` uses GCC 14.4.0. So `stock` and `again` have the same source and are still two
different programs.

**Two baselines.** `again` is the same source, compiler and flags without the change, so it says what the change does. `stock` is what
users have. Every ratio against either is published.

OpenCV's `GaussianBlur` also filters many columns at once. It gives other results and is no arm.

## Workloads

[`ndimage_lines_cells.py`](ndimage_lines_cells.py) lists the 140 comparisons:

- `gaussian_filter` with sigma 1 and 2, `uniform_filter` of size 5 and `spline_filter` of order 3 on 1080 x 1920 and
  2000 x 2000, and on 150 x 150 x 150 without sigma 2. `float32`, partly also `float64` and `uint8`.
- **A bad case of the old code:** 2048 x 2048 and 160 x 160 x 160. There the elements of a column share very few cache sets. These two
  sizes flatter the patch. They are listed after the others and are not primary. `float32` images of 1080 x 1920 have a little of this too: a column uses 8 of the 64 sets of the first cache.
  On 2000 x 2000 it uses all.
- Lines that are not next to each other in memory: every second element, Fortran order, complex numbers.
- **Where version 4 lost:** filters with the least work for each element (`uniform_filter1d` of size 3, `correlate1d` with [-1, 0, 1]) and the spline filter, along one
  axis. The 16 lines of a group are scattered, or they cross rows: an RGB image of 300 x 300 x 3 along its width, one colour `x[..., 0]` of an RGB image, complex numbers, a field of a record array, and `uint8`
  volumes along the middle axis. Also `uint8` 64 x 64 along the first axis.
- Where the patch could also lose: 3 to 100,000 elements in one line, 2 to 31 lines, a few long lines, and lines just below and above the size
  of SciPy's buffer. Also calls along one axis on 16 x 16, 64 x 64 and 1 x 100,000.
- Programs: `canny`, `structural_similarity` and `gaussian` of scikit-image on a photograph of 512 x 512, and `zoom` and `rotate` of 1080 x 1920.

## Protocol

[Paired blocks](README.md), 30 per comparison, both placements, three seeds, a fresh copy of every
module for each seed, byte equality of every output, sessions on CPU 11 and then CPU 14 at one
revision. One thread.

A session runs in 65 [parts](parts.py) and takes about 25 minutes. By the times of the last screen no part takes more than 40 seconds, because another program disturbs this machine about once a minute.
Where the five pairs of arms of a comparison would take longer, they are spread over two or more parts. A pair always has its three seeds in one part.
No comparison has fewer blocks or rounds than the others for that: the long calls already run only once in a block. The expected times in `ndimage_lines_cells.py` only set where the
list is cut. All limits hold for each part by itself. A part is repeated only if the driver rejects it for its
host, and the archive lists each such rejection.

## Decisions

A run is one comparison with one seed, placement and session, so a comparison has 12 runs. `again` has one placement, so `again` against `stock` has 6.

- **Primary**: six comparisons, all `float32`, each with its own limit. A gain counts if the 95% interval of every one of the 12
  runs lies above the limit, against `again` and against `stock`. Each is judged alone. The limits lie well below the [last screen](#the-screen-behind-the-limits).

| Comparison | Limit | Lowest run of the screen | Why this limit |
|---|---:|---:|---|
| gaussian, sigma 1, 1080 x 1920 | 2.5 | 3.20 | `canny` and the gaussian of scikit-image use it, so it is worth a patch only if most of the gain in the screen is real |
| spline, order 3, 1080 x 1920 | 3.0 | 3.96 | Its steps depend on each other, so lines side by side should help it most. Below 3 this explanation would be in doubt |
| uniform, size 5, 1080 x 1920 | 1.8 | 2.60 | `structural_similarity` uses it. The filter does the least work, so copying weighs most, and the limit leaves the most room for the memory of another session |
| gaussian, sigma 1, 2000 x 2000 | 1.6 | 2.05 | No cache conflicts, so this is the gain without the help of the size |
| spline, order 3, 2000 x 2000 | 2.2 | 2.91 | The same |
| uniform, size 5, 2000 x 2000 | 1.2 | 1.45 | The smallest gain of all. Identical code [differs between sessions](../docs/retime.md), and 1.2 is still clear of that |

- Sigma 2 runs the same code as sigma 1 with more work for each element. It is no primary comparison.
- **`uniform_filter` depends on [SciPy PR 27355](https://github.com/scipy/scipy/pull/27355)**, which is open and would change the results of `uniform_filter1d` with a compensated sum. If it is merged, both results for this
  filter are about a function that SciPy no longer has. They would not carry over. The gaussian and spline filters do not use this function and stand without it.
- **A loss** is a median ratio below 0.95. A comparison blocks if at least two of the six runs of one session
  lose. One such run alone is listed as an accident. The [plan of LinRec](lin-rec-plan.md#what-changed-after-the-first-sessions)
  says why. Every loss is listed in the study.
- **One exception, for the wheel only.** A loss against `stock` does not block if `again` against `stock` is itself below 0.97 for the same comparison in
  the same session (median of its three runs). Then SciPy's own unchanged source is slower in this build. A loss against `again` always blocks.
- **Controls**: `minimum_filter1d` on 1 x 100,000 and 64 x 64, `maximum_filter` on 2000 x 2000 and `median_filter` on 64 x 64. The patch leaves these
  filters alone, and that is checked, not assumed. [`unchanged.py`](scipy_ndimage/unchanged.py) compares the machine code of
  each function of the module in `again` and `pass`, with everything that it can call. The driver notes which functions a call takes from the module. A call is a control only if
  all of them have equal code. The reader requires that these are exactly the controls listed here. Both arms then run the same
  instructions at other addresses. A loss in a control is listed and does not block.
- Nothing is excluded after the runs. A different output byte in any run stops the session and refutes the claim.
- One machine and one thread. Nothing is claimed for other CPUs, other compilers or a SciPy built for AVX2.

## The size limit

Only full groups of 16 lines take the new code. Fewer lines, and what is left over, take SciPy's own loops. A line that
does not fit in SciPy's buffer of 256,000 bytes (about 32,000 elements) is filtered alone, as before. There is no other limit.

## What the screens changed

In the order in which it happened, all before any official session. None of this is evidence, and none of these numbers may be quoted as a result.

1. **Integer outputs.** The first version converted 16 results at once to every type. For a value that does not fit in an integer type C
   leaves the result open, and the vector code gave other values than the wheel. Integer outputs keep the old
   expression, element by element.
2. **NaN bits.** `again` already keeps other NaNs than the wheel in some calls. So the tests count such results and require
   all other bits to be equal.
3. **The second version lost.** It changed the copy functions for every filter. `spline_filter` on one line of 100,000
   elements ran at 0.58 times and `minimum_filter1d` at 0.45 to 0.94 times the speed of the wheel. All speed limits passed.
4. **The third version lost too.** After a repair of these paths `minimum_filter1d` was still at 0.943 (64 x 64) and 0.928 times (1 x 100,000) the speed of the
   wheel, as the mean of two sessions. The limit was 0.95, fixed before. So this version failed.
5. **The fourth version had a smaller scope.** `minimum_filter1d`, `maximum_filter1d` and `generic_filter1d` keep SciPy's own functions.
   This gives up 1.8 times for `minimum_filter` on 2048 x 2048, and 2 to 4 times for a gaussian on one long line, for which the third
   version computed several outputs of a line side by side.
6. **The fourth version failed.** Its rule was written before the timing: two of six runs below 0.95 in any comparison inside the scope. `uniform_filter` of size 5 on a complex
   600 x 600 image ran at 0.914 to 0.944 times the speed of `again` in all six runs. The other 108 comparisons inside the scope had no run below 0.95.
7. **The first explanation was wrong.** It said that such arrays lose because neither their lines nor their elements are adjacent, and that ordinary arrays keep the gain. Runs along one axis showed
   something else. Along the last axis such arrays gained. An ordinary RGB image lost along its width: 0.83 times for `uniform_filter1d` and `correlate1d` of three elements. The
   comparisons of the plan had not shown it, because their filters had more work for each element. Hence the comparisons of 3 elements above.
8. **The cause was the copy loop.** For lines that are not adjacent it had a loop over a single element inside the loop over the 16 lines: 16 instructions for each `float32`, and about 4 in SciPy's loop
   for one line. The fifth version has no such inner loop. That is its only change, and there is no rule about layouts.
9. **The fifth version passed.** The rule was the same. None of the 816 runs inside the scope against `again` was below 0.95, and none of the 816 against `stock`. This is the version of the plan.

## The screen behind the limits

The fifth version ran once through all comparisons on CPU 11 on 2026-12-23, with 9 blocks for each run in place of 30. Medians of six runs, with the lowest and the highest:

| | Against `again` | Against `stock` |
|---|---:|---:|
| gaussian, sigma 1, 1080 x 1920 | 3.27 (3.23 to 3.32) | 3.21 (3.20 to 3.23) |
| gaussian, sigma 2, 1080 x 1920 | 3.08 (3.07 to 3.12) | 3.04 (3.02 to 3.09) |
| spline, 1080 x 1920 | 4.03 (3.96 to 4.13) | 4.02 (3.99 to 4.19) |
| uniform, 1080 x 1920 | 2.65 (2.63 to 2.67) | 2.68 (2.60 to 2.71) |
| gaussian, sigma 1, 2000 x 2000 | 2.16 (2.13 to 2.19) | 2.10 (2.05 to 2.11) |
| gaussian, sigma 2, 2000 x 2000 | 2.29 (2.26 to 2.33) | 2.26 (2.23 to 2.31) |
| spline, 2000 x 2000 | 3.00 (2.91 to 3.01) | 3.01 (2.94 to 3.04) |
| uniform, 2000 x 2000 | 1.47 (1.45 to 1.52) | 1.48 (1.45 to 1.50) |
| `uint8` 1080 x 1920, uniform | 1.72 (1.71 to 1.73) | 1.73 (1.71 to 1.73) |
| Bad case: gaussian, sigma 1, 2048 x 2048 | 5.89 (5.15 to 6.39) | 5.84 (5.67 to 6.28) |
| `canny`, sigma 1, 512 x 512 | 3.05 (2.64 to 3.07) | 3.03 (2.61 to 3.07) |
| `structural_similarity`, 512 x 512 | 2.40 (2.39 to 2.43) | 2.41 (2.40 to 2.42) |
| `zoom` by one half | 1.84 (1.83 to 1.85) | 1.84 (1.83 to 1.85) |
| `rotate` | 1.17 (1.16 to 1.18) | 1.12 (1.11 to 1.13) |
| `zoom` by two | 1.06 (1.06 to 1.07) | 1.05 (1.05 to 1.05) |

- The lowest median inside the scope is 0.994 against `again` (`spline3` on 3 elements) and 0.973 against `stock` (`correlate1d` along the last axis of 1 x 100,000, one line, which takes SciPy's own loops).
  The lowest single run is 0.972 and 0.964, both for `spline3` on very small arrays.
- **Where version 4 lost** the lowest median is 1.35 for `uniform_filter` of size 5 on the complex image (0.91 to 0.94 before) and 1.39 for `uniform_filter1d` along the width of the RGB image (0.83 before).
- **Controls do lose.** `minimum_filter1d` on 1 x 100,000 ran at 0.93 to 0.94 times the speed of the wheel in all six runs, and `median_filter` on 64 x 64 at 0.92 to 0.96 times that of `again`. The machine code is the same as in `again`. So a loss of 5 to 7% can come
  from the place in memory or from the build. That is why the plan has controls, and why two of six runs are needed for a loss.
