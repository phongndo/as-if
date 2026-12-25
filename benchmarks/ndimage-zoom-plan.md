# Output pixels side by side in scipy.ndimage: plan

Written on 2026-12-23, before any official run. Exploratory runs on the same machine guided it and are not evidence. [What they changed](#what-the-exploratory-runs-changed) and
[the kill test](#the-kill-test) are at the end.

**Question.** [`lanes.patch`](scipy_zoom/lanes.patch) lets `zoom`, `shift`, `rotate`, `affine_transform` and `map_coordinates` of `scipy.ndimage` compute several output elements side by side.
They return the same words, with [two exceptions](../docs/ndimage-zoom.md#findings): which of two NaNs is kept, and `int64` output of values that do not fit. Where the output lies in the memory of the input, these two can spread to other elements. How much time does that save?

## Builds

| Arm | Meaning |
|---|---|
| `stock` | The module `scipy.ndimage._nd_image` of the SciPy 1.18.1 wheel, unchanged |
| `main` | The module of SciPy's main branch at `37167666`, built here with GCC 14 like a release of SciPy |
| `pass` | The same with the patch |
| `pass-alt` | The code of `pass`, where every function begins 16 bytes later modulo 64. [`shift.py`](scipy_ndimage/shift.py) moves them, and the build stops if one stays |

[`build.sh`](scipy_zoom/build.sh) loads 17 files of SciPy one by one and stops if one cannot be had after six tries. It ends with a stamp: SHA-256 of its sources, of the compiler's version, of the list of unchanged functions and of the four modules. The driver refuses to run if any of
these files is missing or differs, and each part records the list.

Plain x86-64, as the wheels are. The compiler of Nix adds options that a release has not, and the build turns them off. [`plain.py`](scipy_zoom/plain.py) looks for their traces in the finished modules, and compares what each
exports and which versions of libm's functions it links with the wheel's own module. The build stops at a difference. The Python part of SciPy, NumPy 2.5.5 and scikit-image 0.26.0 come from their wheels for all arms.

**Two baselines.** `main` has the same source, compiler and flags without the change, so it says what the change does. `stock` is what users have. It is an older source: main has another rule for
coordinates far outside of the input, and refuses those that are not finite. `main` is the slower one of the two in `rotate`, `affine_transform`, `map_coordinates` and `zoom` of a single line, and
[that comes from its source](#the-screen-on-the-fifth-version) and not from this build. So the gain over the wheel is smaller there. Every ratio against either is published, and every limit holds against both.

Two of the comparisons have no `stock`: `rotate` and `map_coordinates` in the mode `nearest` with points far outside. Main bounds such points before it computes weights, and its last bits differ from those of 1.18.1. In all other
comparisons all arms give the same words, and in these two `main`, `pass` and `pass-alt` do.

**Rivals are no arms.** They give other results, except nnU-Net's own `resize_order3`, which covers one case. The [study](../docs/ndimage-zoom.md) says what an exploratory run with them showed.

## Workloads

[`ndimage_zoom_cells.py`](ndimage_zoom_cells.py) lists the 80 comparisons. The names end with the order of the spline, and `raw` means without the prefilter, which the patch does not touch.

- `zoom` by 2, by one half and by one tenth, `shift` and `rotate` on 512 x 512 `float64`, orders 0 to 3, partly also `float32` and `uint8`, and three calls on 1080 x 1920 `uint8`.
- `map_coordinates` on 512 x 512 with a point near each element, and with 15 of 16 points outside of the image, for four boundaries.
- An RGB image, volumes of 32, 48 and 64 elements along each axis, and `resize` of scikit-image on a volume, which calls `ndimage.zoom`.
- **Where the patch could lose:** images of 4 x 4, 8 x 8 and 32 x 32, one line of 10 to 100,000 elements, arrays with two rows or two columns, and `map_coordinates` at 1, 8, 10, 100 and 1000 points.

## Protocol

[Paired blocks](README.md), 30 per comparison, both placements, three seeds, a fresh copy of every module for each seed, byte equality of every output, sessions on CPU 11 and then CPU 14 at one
revision. One thread. Every call finds the memory of the last result free.

**Inputs in turn.** A comparison goes over as many different inputs as make 64 MiB together, at most 256, each with its own numbers and coordinates. That is twice the last cache that one core of this processor can use, so a call on a whole image finds its
input in memory, as a program does that works on one image after the other. The two arms are half a round apart, so that none finds an input that the other has just read. The words to expect of each input come from `pass`, and the last call of every
block in every arm must return them. `--check` compares all inputs in all arms without a clock.

A session runs in 22 [parts](parts.py) and takes about 14 minutes: with 9 blocks instead of 30 it took 256 seconds. The pairs of a long comparison are spread over two or more parts. All limits hold for each part by itself. A part
is repeated only if the driver rejects it for its host, and the archive lists each such rejection.

## Decisions

A run is one comparison with one seed, placement and session, so a comparison has 12 runs. `main` has one placement, so `main` against `stock` has 6.

Two kinds of claims have a limit. For both, the 95% interval of every one of the 12 runs must lie above it, against `main` and against `stock`.

- **Primary**: three comparisons. Each is judged alone, and one below its limit refutes the claim and stops the publication.

| Comparison | Limit | Lowest run of the kill test, against `main` | Why this limit |
|---|---:|---:|---|
| `zoom` by 2, order 3, no prefilter, 512 x 512 `float64` | 8.0 | 12.33 | Each element is a sum of 16 products, so this sum should gain most. Below 8 the explanation would be in doubt |
| `zoom` by 2, order 1, 512 x 512 `float64` | 5.5 | 8.55 | The most used order, with the least work for each element |
| `rotate` by 30 degrees, order 1, 512 x 512 `float64` | 2.0 | 3.11 | Every point has its own weights and its own place in the input. [This limit moved twice](#the-limit-of-rotate-with-order-1) |

- **Second claim**: `rotate` by 30 degrees, order 3, 512 x 512 `float64`, is at least 2 times as fast. That was its limit in the kill test, where the lowest run had 2.09. The patch leaves the prefilter alone, which takes about
  3.3 of the 7.4 ms, so this limit is close and says little about the patch. It does not block. If one run misses it, the study gives the range and does not say "at least 2 times". The reader writes that sentence.
- **A loss** is a median ratio below 0.95, in any comparison, also in those with a limit. A comparison blocks if at least two of the six runs of one session lose. One such run alone is listed as an accident. Every loss is listed in the study.
- **One exception, for the wheel only.** A loss against `stock` does not block if `main` against `stock` is itself below 0.97 for the same comparison in the same session (median of its three runs). A loss
  against `main` always blocks.
- **Controls**: `gaussian_filter`, `uniform_filter` and `spline_filter`. The patch leaves them alone, and that is checked, not assumed: [`unchanged_addresses.py`](scipy_ndimage/unchanged_addresses.py) compares the machine
  code of each function of the module in `main` and `pass`, with everything that it can call, and the driver notes which functions a call takes. It compares the list with the plan before its first timed call. The reader requires that exactly these calls are controls. A
  loss in a control is listed and does not block.
- Nothing is excluded after the runs. A different output byte in any run stops the session and refutes the claim.
- One machine and one thread. Nothing is claimed for the speed on other CPUs, with other compilers or in a SciPy built for AVX2.

## Where the old loop stays

- `zoom` and `shift`: one-dimensional arrays, fewer than 4 output lines, fewer than 32 output elements, or more than 64 input lines for one output line. Also an output whose own elements share memory, which only tricks like `as_strided` make.
- `rotate`, `affine_transform` with a full matrix, and `map_coordinates`: fewer than 8 points, more than four input axes, more than 256 input elements for one point, or an input axis of more than 2^30 elements.
- `geometric_transform`, with a Python function or a `LowLevelCallable`.
- All of them: an input or output without elements, an output that shares memory with the input, the coordinates or the matrix, and a call for whose tables there is no memory. Types that SciPy refuses, such as `float16`, are refused as before.

`affine_transform` with a diagonal matrix, or with one number for each axis, is a `zoom` and `shift` in SciPy and counts as one here.

## What the exploratory runs changed

None of this is evidence, and none of these numbers may be quoted as a result.

1. **Points outside of the image.** In the first version `map_coordinates` with nearly all points outside took 1.2 times the instructions of today's code in mode `reflect`. The second version maps far coordinates before it
   computes weights, and takes the elements at the edges from tables.
2. **Integers of 64 bits.** A double of 2^63 or more has no value in `int64`, and C does not say what a cast gives. SciPy's wheel stores the largest integer, the same source built here with GCC 14 the smallest. The third
   version compares first and stores what the wheel stores.
3. **Fused multiply-add.** Clang fuses a product and a sum inside of one expression. The old code has them in two statements. The third version had them in one, and 7,659 of 63,274 random calls differed when both were built with
   Clang and `-mfma`. In the fourth version each product has its own statement. No call differed then, and the x86-64 module of GCC 14 is the same file, byte by byte.
4. **Three of 36 planted errors were missed at first.** One was no error. The other two needed longer lines and outputs that run backwards over the coordinates. The test has both now.

**Six changes after the plan and before the first session**, on 2026-12-23 and 2026-12-24. The first two make the fifth version of the patch, the third concerns the build, the fourth how the time is taken, the fifth makes the sixth version and the last the seventh:

5. **Small integers on a Mac.** A screen on an Apple M5 Pro (Apple's Clang 21.0.0, `-O3`) ran the fourth version against `main`. `zoom` by one half with order 1 on a `uint8` image of 1080 x 1920 ran at 0.91 to 0.94 times the speed, and the
   same call on 512 x 512 `float64` gained 4.7 times. The patch loaded two input elements at a time. For integers of one byte Clang 18 and 21 insert them into a register that still holds the products of the pair before, so each pair waits for
   the last one. LLVM's model of the Apple M1 gives 10 cycles for each byte. Integers of one and two bytes now have a loop of their own, with 1.3 cycles in the model. With two bytes these compilers still
   insert into an old register, and the model gives 2.5 to 5.5 cycles. On this machine the new loop ran at 0.99 to 1.02 times the speed of the old one for `uint8` and 1.10 to 1.11 for `uint16`. The other types keep their loop.
6. **A matrix inside of the output.** `affine_transform` reads its matrix for every point. If the matrix is a part of the output, the old loop changes it on the way. The patch works on 64 points at a time and then gave other results. Now such a call takes the old loop. The
   right answer for such a call is not defined, and today's code gave the result without shared memory in 4 of 346 calls.
7. **The build was no release build.** Until 2026-12-24 `main`, `pass` and `pass-alt` were compiled with options that Nix adds by itself: frame pointers, checks of the stack, registers cleared before each return, defined
   overflow of integers, and another way to variables of a thread. They also exported all 43 functions of the module and called them through a table, and they linked newer versions of `pow` and `fmod`. The wheel has none of that. The unpatched code makes a call or a jump
   for each element and can pay more for this than the patch, which then looks better than it is. All arms are now built like the wheel, and all tests ran again on these modules.

8. **Inputs in turn.** Until 2026-12-24 a comparison called a function on one input again and again. 13 calls were timed both ways, with one input and with 64 MiB of inputs in turn. The gain over `main` fell from 4.67 to 3.26 for `zoom` by one half, from
   3.11 to 2.68 for `rotate` with order 1, and from 6.93 to 6.13 for `shift` by 2.5. It rose from 2.30 to 2.64 for `map_coordinates` at 1000 points, and moved by less than 9% in the other nine. The first three read their input so fast, or so far apart,
   that the memory counts. Now all comparisons take their inputs in turn.

   The driver then ran one part with a clock, 9 blocks for each comparison and nothing refused. The medians of its runs, over three seeds and both layouts:

   | | Against `main` | Against `stock` |
   |---|---:|---:|
   | `zoom` by 2, order 1 | 7.79 to 7.92 | 7.54 to 7.71 |
   | `rotate` by 30 degrees, order 1 | 2.56 to 2.64 | 2.26 to 2.57 |
   | `rotate` by 30 degrees, order 3 | 2.12 to 2.15 | 1.98 to 2.01 |

9. **Two faults that a second reader found.** For an input without elements in mode `grid-constant`, `zoom` and `shift` read memory in front of or behind the input. The values were not used, so the results were right and no comparison of them could show it. NumPy gives
   an array without elements some memory, and an empty slice points to the start of its array, so neither did any harm. Only an empty array laid over other memory could crash, with a closed page behind it. So this repair is small. And the rows of an output are written in blocks, so where elements of the output share memory with each other, another one was written last than in SciPy. Both kinds of calls now take the old loop. The test draws both, and it runs random
   calls with the pages next to the input, the output and the coordinates closed. The source of the timed loops is the same, but
   the compiler made other machine code of them, so numbers from before are not those of the sixth version.
10. **Strides of an axis of length 1.** NumPy allows any stride there, because nothing is read with it. The sixth version negated, added and multiplied such strides of the output and the coordinates, which overflows for the lowest `int64`. No result was wrong, but C leaves such an
   overflow open, and GCC's sanitizer reported it in calls where it reports nothing for SciPy. The seventh version takes 0 for them wherever it reads one. The source of the loops over the elements of a line is the same. For the input SciPy computes in the same way, and the patch keeps that.

### The limit of rotate with order 1

It was lowered after a look at data, so here is its whole history. Before any timing it was 2.0. After the kill test, which had 3.11 to 3.16 against `main` with one input for each comparison and the old build, it became 2.3. With inputs in turn the
exploratory part above had 2.26 to 2.57 against the wheel, and five of six lower ends of the 95% intervals lay below 2.3, the lowest at 2.22. So 2.3 would most likely have refused the claim. On 2026-12-24, before any official session, the limit went back to 2.0, against `main`
and against the wheel. That was the last change of a limit. If a later exploratory run of the whole plan misses one, the patch or the claim changes and not the limit. The study leads with the range against the wheel, which is the lower one.

## The whole plan on the sixth version

One session of all 22 parts on CPU 11 on 2026-12-24, with 9 blocks for each comparison. The driver refused part 12 five times and parts 11 and 13 twice each, for other work on the host. Each was repeated until it was complete, before anyone read its times. Six runs for each entry, lowest to highest:

| 512 x 512 `float64` | Limit | Against `main` | Against `stock` | Lowest end of a 95% interval |
|---|---:|---:|---:|---:|
| `zoom` by 2, order 3, no prefilter | 8.0 | 11.40 to 11.64 | 11.57 to 11.73 | 11.36 |
| `zoom` by 2, order 1 | 5.5 | 7.76 to 7.89 | 7.38 to 7.59 | 7.33 |
| `rotate` by 30 degrees, order 1 | 2.0 | 2.54 to 2.76 | 2.32 to 2.64 | 2.22 |
| `rotate` by 30 degrees, order 3 (second claim) | 2.0 | 2.11 to 2.14 | 1.97 to 2.00 | 1.95 |

So the second claim will most likely miss its limit against the wheel. No limit changes. No run was below 0.95 against `main`, the lowest had 0.977. Against the wheel only `zoom` of one line of 1000 or 100,000 elements was, with 0.906 to 0.926, for the reason that the next section gives.

**The seventh version** changes the strides of item 10 and nothing else in the C code. GCC then made other machine code of `NI_ZoomShiftLanes` and `NI_GeometricTransformLanes`, so the parts with the claims and the small calls ran again on the same day, five of the 22. The driver refused one of them once. Lowest to highest of six runs:

| 512 x 512 `float64` | Limit | Against `main` | Against `stock` | Lowest end of a 95% interval |
|---|---:|---:|---:|---:|
| `zoom` by 2, order 3, no prefilter | 8.0 | 11.52 to 11.76 | 11.82 to 11.92 | 11.50 |
| `zoom` by 2, order 1 | 5.5 | 7.70 to 7.93 | 7.48 to 7.62 | 7.36 |
| `rotate` by 30 degrees, order 1 | 2.0 | 2.60 to 3.06 | 2.25 to 2.41 | 2.21 |
| `rotate` by 30 degrees, order 3 (second claim) | 2.0 | 2.12 to 2.15 | 1.99 to 2.02 | 1.98 |

In these five parts the medians of all comparisons of the patch are 0.979 to 1.018 times those of the sixth version. Again only `zoom` of one line was below 0.95, against the wheel, with 0.888 to 0.927. The other 17 parts were not timed with this version before the official sessions.

## The screen on the fifth version

Six runs of all 80 comparisons on CPU 11 on 2026-12-24, with one input for each comparison. The limits against `main` had to hold and no comparison was allowed to lose in two runs. This was the fifth version. The loops of the sixth have the same source and other machine code, so an exploratory run of the whole plan [followed](#the-whole-plan-on-the-sixth-version).

| 512 x 512 `float64` | Against `main`, median (lowest to highest) | `stock` against `main` |
|---|---:|---:|
| `zoom` by 2, order 3, no prefilter | 12.17 (12.15 to 12.19) | 1.01 |
| `zoom` by 2, order 1 | 8.69 (8.57 to 8.72) | 0.97 |
| `rotate` by 30 degrees, order 1 | 3.04 (3.03 to 3.10) | 0.85 |
| `rotate` by 30 degrees, order 3 | 2.07 (2.03 to 2.12) | 0.93 |

No run of the patch was below 0.95 against `main`. The lowest had 0.968.

**Why `main` is slower than the wheel.** The source of 1.18.1, built with the script of this plan, was timed beside both, in six runs of 18 calls. It ran at the speed of the wheel: 1.00 in the median, 0.93 (`zoom` by 2 with order 1) to 1.06. `main` ran at 0.80 to 0.94 times the speed
of that build in `rotate`, `affine_transform`, `map_coordinates` and `zoom` of one or two lines. Its source tests each coordinate for `isfinite` and allocates its small tables through Python.
Which of the changes costs how much was not measured. Against the wheel the patch had 2.57 for `rotate` with order 1, 1.95 with order 3, and **0.92 for `zoom` of one line of 1000 or 100,000 elements**, where the patch keeps the loop of `main` and `main` itself has 0.90.

## The kill test

**It ran on the old build**, with the options of item 7 in both arms, so its numbers may be too high.

The third version ran once on CPU 11 on 2026-12-23, in six processes with 5 or 11 blocks for each call, against `main`. The input lay at two addresses modulo 4096, and the code at one place. Its limits had been set before any timing: 3 for `zoom` with order 3, 2 for the other three, and no
loss in two of six runs.

| | Times faster than `main`, median of six runs (lowest to highest) |
|---|---:|
| `zoom` by 2, order 3, no prefilter, 512 x 512 `float64` | 12.35 (12.33 to 12.45) |
| `zoom` by 2, order 1, 512 x 512 `float64` | 8.59 (8.55 to 8.61) |
| `rotate` by 30 degrees, order 1, 512 x 512 `float64` | 3.13 (3.11 to 3.16) |
| `rotate` by 30 degrees, order 3, 512 x 512 `float64` | 2.11 (2.09 to 2.11) |
| `zoom` by 2, order 3 with prefilter | 5.58 (5.56 to 5.63) |
| `zoom` by 2, order 1, `uint8` | 7.21 (7.15 to 7.29) |
| `shift` by 2.5, order 3 with prefilter | 2.50 (2.47 to 2.51) |
| RGB image, `zoom` by (2, 2, 1), order 1 | 2.24 (2.18 to 2.28) |
| `map_coordinates`, order 1 | 3.16 (3.10 to 3.22) |
| `map_coordinates`, order 1, `reflect`, 15 of 16 points outside | 1.66 (1.58 to 1.66) |
| Volume of 48 x 48 x 48 `float32`, `zoom` by 2, order 1 | 10.23 (10.18 to 10.27) |
| One line of 100,000 elements, `zoom` by 2, order 1 | 1.01 (1.01 to 1.02) |
| 8 x 8, `zoom` by 2, order 1 | 1.29 (1.28 to 1.29) |
| 8 x 8, `shift` by 0.5, order 0 | 0.98 (0.98 to 0.99) |
| `map_coordinates` at 1 point, order 1 | 0.98 (0.98 to 0.99) |
| `map_coordinates` at 100 points, order 1 | 1.36 (1.34 to 1.37) |

- No run of the 60 calls was below 0.95. The lowest was 0.977.
- `rotate` with order 3 came close to its limit of 2. Its prefilter runs in both arms, and the patch leaves it alone. [`lines.patch`](scipy_ndimage/lines.patch) makes that step faster. The two patches
  change different functions and are measured apart.
- The module of the fourth version, built in the same way, was the same file as the one that was timed, byte by byte. The fifth is not.

## Corrections after the audit on 2026-12-24

The text above is that of the sessions, unchanged.

- **Item 10 says too much about the input.** It says that SciPy computes with the stride of such an axis in the same way. The patch computes with it too, partly as a pointer, so it can overflow where SciPy's integers do not. No result was wrong in our calls.
- **Records.** [`ndimage-zoom-screens.json`](evidence/ndimage-zoom-screens.json) has the runs behind the exploratory numbers of this plan, with the date, the hashes of the modules and the flags, and hashes of the logs that it was made from. A unit test compares the numbers above with it. Four logs do not have the hash of the module, and the file says so: the Mac's screen, the instructions of the first version, the fused operations of the third version, and the first run of the planted errors. The last three were not timed, and they have no flags either.
- **Four numbers are 0.01 too high**, because they were rounded twice. `zoom` by 2 in the screen of the fifth version: 8.69 is 8.68, and in its exploratory part against the wheel: 7.71 is 7.70. `map_coordinates` at 1000 points with inputs in turn: 2.64 is 2.63. `rotate` with order 1 in the comparison of sources: 2.57 is 2.56.
- **The Mac's screen ran under load** (item 5). The load average was 3.9 when it began.
- **These numbers have no record:** 4 of 346 calls (item 6), and 3.3 ms for the prefilter (second claim).
