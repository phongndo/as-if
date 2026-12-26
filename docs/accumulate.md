# Running sums over rows in NumPy

[Patch](../benchmarks/numpy_accumulate/accumulate.patch) ·
[Proof](../AsIf/Optimizations/AccumulateLanes.lean) ·
[Tests](../tests/kernels/accumulate.py) ·
[Plan](../benchmarks/accumulate-plan.md)

```python
numpy.cumsum(a, axis=0)
```

For an array in C order, a running sum down the columns needs
`out[i][j] = out[i-1][j] + a[i][j]`. The original loop computes one
column at a time. Each step jumps over a whole row and depends on
the previous step. On wide arrays this can leave most of each
cache line unused until another column is read.

The patch swaps the two loops when that brings neighbours together:

```c
for (i = 1; i < count; i++)                  /* one block of columns, 64 KiB wide */
    loop(out[i-1], arr[i], out[i], n);       /* the ufunc's own vector loop */
```

Each column keeps its original operation order. Equal result words also
require the inner loop to implement the same operation for each length
and stride. The tests found differences in [NaN selection](#findings)
and in [partially written output after `timedelta64` overflow](#limits).

**Result.** `cumsum(axis=0)` of a 1,000 x 1,000 array is 5.0 to 6.7 times as fast as in NumPy main, and of 1,000 rows with 100
columns 13.6 to 15.5 times. Adding this patch to pull request 33591 gives
2.2 to 2.8 and 4.6 to 4.9 times the speed of that pull request alone.
With the allocator settings [below](#measurements), unmodified library
functions also gain over main. Scikit-image's `integral_image` gains 3.5 to 4.8 times, xarray's `cumsum` over time
4.0 to 4.1, pandas' `cumsum` 2.3 to 2.5, `threshold_sauvola` 1.4.

## Measurements

Two sessions of each suite of the [plan](../benchmarks/accumulate-plan.md), which was fixed first, on CPU 11 and CPU 14 of a Ryzen 9 9950X,
one thread. Calls were timed at `6e54154d` (`a04df947` on main has the same files) and the library functions at `611082f2`. The
[reader](../benchmarks/accumulate_evidence.py) replays them from the archives, and `--show` prints every comparison. A range covers the medians
of all twelve cells: three seeds, two link orders, two sessions. The host rejected 61 parts, which ran again. 44 of them come from one
session that a script of ours disturbed.

Speed of the patch against NumPy main (`stock`), and of the patch together with pull request 33591 against that pull request alone (`register`):

| Calls along the first axis, `float64` unless named | `stock` | `register` |
|---|---:|---:|
| `cumsum`, 1,000 x 100 (primary) | 13.6 to 15.5 | 4.6 to 4.9 |
| `cumsum`, 1,000 x 1,000 (primary) | 5.0 to 6.7 | 2.2 to 2.8 |
| `cumsum`, 1,500 x 2,000 (primary) | 5.1 to 5.4 | 2.3 to 2.4 |
| the same, each result in new memory | 2.7 to 2.8 | 1.5 to 1.6 |
| `cummax` (`maximum.accumulate`), 1,000 x 1,000 | 4.1 to 4.6 | 4.1 to 4.5 |
| `cumsum`, `float32`, 1,000 x 1,000 | 23 to 29 | 7.1 to 10 |
| `cumsum`, 365 x 73 x 144 | 4.7 to 5.6 | 2.2 to 2.4 |
| `cumsum`, 20 x 100,000 | 4.4 to 4.9 | 2.6 to 3.0 |
| `cumsum`, 10 x 100 | 2.5 to 2.6 | 1.8 to 2.0 |
| `cumsum`, 100 x 32, the narrowest that changes | 4.7 to 4.8 | 1.3 to 1.4 |
| the same in `timedelta64` | 1.0 to 1.1 | 1.0 to 1.1 |
| `cumsum`, 1,024 x 1,024, a bad size for the old code | 14 to 17 | 12 to 14 |

| Unmodified library functions | `stock` | `register` |
|---|---:|---:|
| scikit-image `integral_image`, 512 x 512 (primary) | 4.4 to 4.8 | 12 to 14 |
| `integral_image`, 1080 x 1920 (primary) | 3.5 to 3.6 | 4.2 to 4.5 |
| scikit-image `threshold_sauvola`, 720 x 1280 | 1.4 | 1.2 |
| xarray `cumsum("time")`, one year of days | 4.0 to 4.1 | 1.5 to 1.7 |
| pandas `cumsum` of a table | 2.3 to 2.5 | 1.4 to 1.5 |
| pandas returns with `cumprod` | 2.0 to 2.2 | 1.3 to 1.4 |
| pandas drawdown with `cummax` | 2.1 to 2.3 | 1.9 to 2.3 |
| `numpy.nancumsum` | 2.6 | 1.4 to 1.5 |
| SciPy `cumulative_trapezoid` | 2.2 | 1.3 to 1.4 |
| pandas `cumsum` of a narrow table, not changed | 0.96 to 1.05 | 1.0 |

The two changes help each other. `integral_image` sums along both axes, and the pull request speeds up the other one. For 512 x 512 a
pixel takes 10.3 to 10.7 ns with main, 6.5 to 7.5 with the pull request, 2.3 with the patch and 0.51 to 0.56 with both.

**No loss blocks.** The plan stops the study if two of the six medians of one session are below 0.95. Arrays that keep the original loop
lie between 0.94 and 1.06. In three of those comparisons one single median is below 0.95: twice for a sum of 10 numbers, which takes
0.3 microseconds, and once for an array in Fortran order.

**Where it does not help.** Arrays with fewer than 32 columns keep the original loop, and so do
sums along the axis that is contiguous in memory: the last one of a C-ordered array, the first one
of a Fortran-ordered array. Narrow arrays would lose. At 2 columns most types were slower by rows in
our screens, and some took several times as long as with pull request 33591. At 24 columns `timedelta64` still
lost several percent in arrays of 100 rows. At 32 columns that case lay between a small loss and a gain,
and most other types gained. `maximum` of `float16` over 1,000 rows
of 32 columns gains at some seeds and hardly at others, see the end of the next table.

**Losses that the first sessions did not contain.** An independent audit found them, and [two sessions of their own](../benchmarks/audit-losses-plan.md) measured them. [Their reader](../benchmarks/audit_losses_evidence.py) prints every number. The shapes were chosen because the audit saw a loss there or beside them,
so the table says how large the losses are, and not how often such calls occur. Each range is that of the medians of twelve runs, as times the speed without the patch. A shape **loses** if two of the six runs of a session have a median below 0.95. The bold ranges do, in both sessions.

| Running sum over the rows of | Against main | Against pull request 33591 |
|---|---|---|
| `int32`, 100 x 32, every second column | **0.94 to 0.97** | **0.84 to 0.87** |
| `int32`, 100 x 32, columns from last to first | **0.93 to 0.96** | **0.85 to 0.87** |
| `int32`, 100 x 32, every second from the last on | **0.93 to 0.96** | **0.84 to 0.88** |
| `int32`, 100 x 40, every second column | 0.97 to 0.99 | **0.87 to 0.91** |
| `int32`, 100 x 40, columns from last to first | 0.96 to 0.98 | **0.86 to 0.90** |
| `int32`, 100 x 40, every second from the last on | **0.90 to 0.96** | **0.82 to 0.88** |
| `int32`, 1,000 x 32, every second column | 1.89 to 1.97 | 1.69 to 2.00 |
| `int32`, 1,000 x 40, every second column | 1.87 to 2.06 | 1.84 to 2.12 |
| `int32`, 1,000 x 40, every second from the last on | 1.82 to 2.04 | 1.81 to 2.12 |
| `int8`, 400 x 47, columns from last to first | 1.20 to 1.22 | **0.84 to 0.85** |
| `uint8`, 400 x 33, every third from the last on | 1.16 to 1.19 | **0.85 to 0.88** |
| `maximum` of `float16`, 1,000 x 32 | 0.95 to 1.20 | 0.95 to 1.21 |

So `int32` over 100 rows loses against the pull request in all six shapes, and against main in four. With 40 columns two shapes stay just above the limit there, and only every second column from the last on loses. Such a call takes about 2 microseconds.
With 1,000 rows the same shapes gain. The sums of `int8` and `uint8` gain against main and lose against the pull request. `maximum` of `float16` has single runs just below 0.95 against both, which is no loss by this rule.
NumPy adds these integers in 64 bits unless the caller names the type or an output of that type, so these losses concern only such calls.

**With glibc's defaults the gain in a library function can vanish in page faults.**
`threshold_sauvola` allocates 16 arrays in each call. Depending on what the process did before, glibc
gives much of that memory back to the kernel and asks for it again in every call. In our first sessions, which had
the defaults, a call on an image of 720 x 1,280 ran 1.12 to 1.34 times as fast with the patch at two of three seeds. At the
third seed the gain was anything from 0.60 to 1.32, because both builds took up to twice their
time and varied from call to call. Against pull request 33591 it was 1.06 to 1.20 at all seeds. The patch
does not allocate, and all builds ask for the same memory. But such a call can spend more time on page faults than
the patch saves, and which build is hit is a matter of luck. The sessions of the other functions had the same defaults
and no blocking loss. The [plan](../benchmarks/accumulate-plan.md#what-changed) has the counts. The final sessions of the
library functions set two limits of glibc, so that a process keeps its memory:

```sh
MALLOC_MMAP_THRESHOLD_=1073741824 MALLOC_TRIM_THRESHOLD_=4294967296
```

**The same happened to `cumsum` itself, and the medians above hide it.** We found this after the study was finished, in the blocks of the
archives. The calls were timed with glibc's defaults, and their page faults were not counted. In 260 of their 792 comparisons the blocks of a build alternate between two times, the longer up to 12.92 times the shorter. The [reader](../benchmarks/accumulate_evidence.py)
counts a build if the medians of its even and its odd blocks differ by at least 2%, and by more than chance does once in 1,000 orders.
The worst case is 365 x 73 x 144 against pull request 33591 at one of the three seeds, in both sessions. In every second block the patch is more than twice as fast. In the others both builds are slow:
in some of them the patch took several times as long as the pull request, in others the pull request several times as long as the patch, and the patch was hit more often. Added up, these calls took slightly longer with the patch than without it.
So which build is hit looks like luck again, but in this state nothing is left of the gain.

**The calls of 8 MB have two states.** `cumsum` and `cumprod` of 1,000 x 1,000 take one of two times, and not for one build alone: the build beside the patched one is slower in the same runs. In 27 of their 48 runs the patched build takes 0.48 to 0.53 ns a number, in the others 0.35 to 0.39.
The slow runs gain least, so the range of 5.0 to 6.7 above holds both. We think that this is the memory: whether the kernel gives large pages, or new ones for each call. The sessions recorded neither.
The driver also starts the processes of the builds in a fixed order, main first, so they cannot show whether that order matters.

The tables give the median over all 30 blocks, as the plan says. Counting only the faster half of the blocks, every run of a primary cell stays above 2.2.
But nearly as many medians of a session would be lower as higher. Most would change little, and `cumprod` of 1,000 x 32 against main and
`cumulative_trapezoid` against the pull request are among the few that would be clearly lower.
The library functions kept their memory and had few faults. In 78 of their 264 comparisons the blocks of a build alternate between two times, the longer up to 1.25 times the shorter. We do not know why.

## What is proved

[Lean](../AsIf/Optimizations/AccumulateLanes.lean), for any operation and any element type:

- `lanes_eq`: one column after the other, and rows in blocks of any widths, write the same
  values. This holds for a separate output and in place.
- `dropped`: a version that loses the last block does not. It is a planted defect.

The proof assumes that the inner loop computes the same function for every length and stride.
That is not true for all of NumPy's loops, see below. It does not read the C code.

## What the patch accepts

One output, no casting between steps, loops that never call Python, and at least 32 columns
that are closer together in memory than the elements of one column. The original code keeps:

- **Loops with a second form.** An accumulate has overlapping operands, for which some loops use
  scalar code. Their vector code gives other bits: `power` and `arctan2` call another math library,
  complex `multiply` uses fused operations, `fmax` and `fmin` treat signalling NaNs differently, and
  `xor` of booleans differs for bytes other than 0 and 1.
- **Object arrays, strings and Python functions**, where the order of the calls is visible.
- **An output whose elements overlap each other**, such as rows with stride 0. Original NumPy
  sums those pairwise.

## Findings

- **Which NaN is kept is not defined, and here the patch does change bits.** Where two different
  NaNs meet, `add` and `multiply` can keep the other one, mostly in the last few columns of a row that
  does not fill a vector. The result is NaN either way, with another sign or payload. NumPy's own
  loops do not agree on this: one call of `numpy.add` on released NumPy 2.5.5 keeps the first NaN in
  the full vectors of a `float32` row and the second one in the rest. The tests count such results
  and require everything else to be equal.
- **Pairwise by accident.** The rule for overlapping outputs is there because random tests
  found a difference in the last bit. A stride of 0 turns the original loop into a reduction.

## Correctness

| Check | Covers | Does not cover |
|---|---|---|
| [Lean](../AsIf/Optimizations/AccumulateLanes.lean) | The exchange of the loops, blocks of any width, in place | The C text, the inner loops |
| `python3 -B tests/kernels/accumulate.py` | 40,000 random calls on each build: all ufuncs with two inputs, 20 types, strides, orders, offsets, overlapping outputs, casts, error states, NaN payloads, infinities, subnormals. Also call order, errors, warnings, user types | It is a sample, on one machine |
| `python3 -B tests/kernels/accumulate.py defects` | Ten defects planted in the C code | |
| NumPy's own tests | Its own cases, and new ones in the patch | |

These need a build of NumPy, so `make check` runs only the proof.

## Prior art

The idea is old. Julia's `accumulate!` runs over the leading dimensions inside the scan, and
Eigen scans packets of neighbouring columns. PyTorch merged the same change for its CPU
`cumsum` on 2026-12-09 ([204295](https://github.com/pytorch/pytorch/pull/204295)). For NumPy we
searched issues and pull requests and found no such proposal. That does not show that there is none.
[Pull request 33591](https://github.com/numpy/numpy/pull/33591) keeps the running value of one
column in a register. It is a baseline here, and the two changes work together.

## A second processor

A screen on an Apple M5 Pro (macOS 27.2.1), not evidence, because the host was not quiet and nothing checked it. NumPy at the same commit was built there without and with the patch, by Apple's
compiler. All answers of the random test were equal in every bit, NaNs included.
[`two_builds.py`](../benchmarks/two_builds.py) timed the cells of [`screen.py`](../benchmarks/numpy_accumulate/screen.py), 20 rounds, two runs.
[The output](../benchmarks/evidence/arm-screens.json) is kept.

| Call | Main | Patch | Times as fast, both runs |
|---|---:|---:|---:|
| `cumsum(axis=0)`, 10 x 100 | 1.05 us | 0.48 us | 2.18, 2.13 |
| 100 x 32 | 6.9 us | 0.91 us | 7.6, 7.2 |
| 1,000 x 32 | 91 us | 6.4 us | 14.3, 14.3 |
| 1,000 x 1,000 | 2.96 ms | 0.18 ms | 16.2, 16.1 |
| 1,000 x 1,000, `float32` | 3.50 ms | 0.09 ms | 38.4, 38.4 |
| 1,000 x 1,000, `int64` | 1.63 ms | 0.18 ms | 9.0, 8.7 |
| `cumprod`, `maximum.accumulate`, 1,000 x 1,000 | 3.0, 2.8 ms | 0.18 ms | 15.1 to 16.2 |
| `nancumsum`, 1,000 x 1,000 | 3.03 ms | 0.43 ms | 7.0, 7.0 |
| Integral image, 512 x 512 | 1.86 ms | 0.64 ms | 2.9, 2.9 |

Four of the five calls that keep the old path stayed at 1.00 to 1.01. The fifth, `cumsum(axis=1)` of 1,000 x 1,000, had 1.01 and 0.81. We think
that this is the place of the arrays in memory: main against itself gave 0.96 there, and in two earlier runs 1.24 and 1.22.

## Limits

- **One known difference: `out` after an `OverflowError` of `timedelta64`.** That loop returns at the first overflow. By columns the other
  lanes of `out` are complete then, by rows they are not: a lane of ones holds 1, 2, 3 with main and 1, 0, 1 with the patch. Error and message are the same.
  The random test had no overflow of a `timedelta64`, so it missed this. A review of a later branch found it on 2026-12-23, by reading.
  The test has the case now and expects the difference. A patch for NumPy should leave `timedelta64` on the old path; at 100 x 32 it gained 1.0 to 1.1, wider arrays of it were not in the sessions.
- The same review found a division by zero for lanes whose strides are 0 in both arrays (strings of size 0). We could not reach it: no loop
  of NumPy for strings is marked as reorderable, so they keep the old path. A type of a user could reach it. A patch for NumPy should allow only the built-in numeric types,
  and only NumPy's own ufuncs: an independent audit wrote a ufunc in C whose loop fuses products only for neighbouring numbers, and its results changed. We know no published package with such a ufunc.
- From reading only: on POWER the vector maximum of -0.0 and +0.0 gives +0.0 where the scalar code keeps the first operand.
- The patch is for NumPy main at `5515fbb2`. The sessions, the planted errors and NumPy's own tests ran only on x86-64 with AVX-512.
  On Arm there is [a screen](#a-second-processor). The list of loops with a second form must be checked again on other processors.
- **The two link orders are one place in the cache lines.** We noticed after the study was finished that the second order moves the code only by multiples
  of 64 bytes. All functions with one address in both libraries begin at the same byte of a cache line, and some even at the same byte of a page. So the two orders
  repeat a measurement, and the study does not show how much the gains depend on where a loop begins. The build on Arm above has other code at other places, and it gains as well.
- **The builds seldom got their arrays at equal places in memory.** We noticed this too after the study was finished: in most comparisons the results, and often the inputs, began at other places
  within a page of 4,096 bytes in one build than in the other. We did not measure what that changes. So a ratio from 0.94 to 1.06 says neither gain nor loss. The gains of the headline are far outside of that range.
- **Nix's compilers added hardening options and frame pointers to all our builds.** Without them, in an exploratory run with two short repeats
  ([times](../benchmarks/evidence/hardening.json), [reader](../benchmarks/hardening_evidence.py)), the ratios in the tables above change by at most 7%, most of
  all that of `cumsum` of 20 x 100,000 against main, which falls by 6% to 7%, except for `maximum` of `float16`, for which these three runs measured 0.95 to
  1.20 with the options and 1.21 to 1.30 without them. No loss goes away, and `int32`, 100 x 40, every second column from the last on, reaches only 0.81 to 0.82
  times the speed of the pull request instead of 0.85 to 0.86. `cumsum` of 2 x 1,000, a cell of the archived sessions that no table shows, is 7.5 to 7.8 times
  as fast as main instead of 8.8 to 9.0, because NumPy's own code takes 21% to 23% longer with the options, while the gains of `cumsum` and `cumprod` of 1,000 x
  32, not shown either, rise.
- One thread. NumPy's accumulate has no threads.
- The library functions were timed in processes that keep their memory. With glibc's defaults page faults
  can hide the gain, see above.
- Nothing was sent to the NumPy project.
