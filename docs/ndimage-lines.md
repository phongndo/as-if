# Lines side by side in scipy.ndimage

[Patch](../benchmarks/scipy_ndimage/lines.patch) ·
[Proof of the exchange](../AsIf/Optimizations/LineBatch.lean) ·
[Tests](../tests/ndimage_lines.py) ·
[Plan](../benchmarks/ndimage-lines-plan.md)

`gaussian_filter`, `uniform_filter` and `spline_filter` of SciPy can filter 16 neighbouring lines of an image at once and return the same bits, except which of two
different NaNs is kept. That holds in all [tests](#tests) on x86-64 with the compiler mode that SciPy sets. All three get faster on ordinary images, `uniform_filter` the least.

**On a Mac with Apple silicon the last bits of long filters change.** Clang fuses products and sums there, and how it does that depends on its vectorizer. The patch cannot write that in C.
Three modules ran on an Apple M5: SciPy's 1.18.1 wheel, which Apple's Clang 15.0.0 built, and the same source with and without the patch, both from Apple's Clang 21.0.0.
[The output](../benchmarks/evidence/arm-screens.json) is kept. So many calls gave other bits:

| Compared | Random calls, of 24,000 | Short lines, of 20,212 |
| --- | ---: | ---: |
| The patch against the wheel | 605 | 5,260 |
| The patch against the same source without it | 529 | 6,166 |
| The wheel against the same source, both without the patch | 767 | 6,166 |

The last row is the compiler alone. The random filters have up to 18 weights, and a Gaussian up to 17 (sigma 2). The test of short lines has up to 14 random weights. Every differing call has a filter with more than 8
weights, or with more than 15 if they are symmetric or antisymmetric. That holds for 2,901 of the random calls and 6,210 of those on short lines. No call up to that limit differed, and none of 24,000 calls with
overlapping arrays. The spline and uniform filters gave the same bits.

**Longer filters.** Of 6,000 calls with 8 to 61 weights, 5,042 differ from the wheel. A Gaussian of sigma 3 has 25. Where two modules differ depends on whether a line is in a group of 16 or left over. In arrays of 40
lines with 1 to 59 weights these lines differed:

| Weights | Patch against the wheel | Patch against the same source without it |
| --- | --- | --- |
| Not symmetric, up to 8 | none | none |
| Not symmetric, from 9 on | only lines left over | only lines in groups |
| Symmetric or antisymmetric, up to 15 | none | none |
| Symmetric or antisymmetric, 17 and 19 | only lines left over | only lines in groups |
| Symmetric or antisymmetric, from 21 on | only lines in groups | only lines in groups |

SciPy looks for symmetry only if the number of weights is odd, as it always is in a Gaussian. All other filters count as not symmetric here.

So today's own answer depends on the number of weights and the compiler, and none of the three is "the" answer. SciPy's wheel for Linux on Arm, from GCC 14.2.1, has no fused instruction in this module.
[Findings](#findings) has the details.

These functions filter an image along one axis after the other. SciPy copies a line into a buffer of doubles, filters it, copies it back and takes the next one. This has two costs:

- **A line across the rows** touches another cache line with every element. The 15 other `float32` numbers in
  that cache line belong to the next 15 lines, which come later.
- **Inside a line** each step of a running sum or a spline filter needs the step before it, so vector instructions cannot help.

The patch copies 16 neighbouring lines into the buffer, interleaved, and filters them side by side:

```c
for (i = 1; i < length; i++)
    for (k = 0; k < 16; k++)              /* one vector loop over the lines */
        c[i * 16 + k] += z * c[(i - 1) * 16 + k];
```

Every line still sees the same operations in the same order. That is why the bits stay the same. [Findings](#findings) has the exception. It is plain C without intrinsics.

**Status: accepted by its [plan](../benchmarks/ndimage-lines-plan.md).** Two sessions in the night to 2026-12-24 at revision `3f94daaf`, on CPU 11 and then CPU 14: 4,200 runs of 30 paired blocks, 420 comparisons, none blocking.
The tables show how many times faster the calls are on one thread: the range of all 24 runs, against the wheel and against its source built here without the patch.
`python3 -B benchmarks/ndimage_lines_evidence.py` replays the verdict, `--show` prints every comparison. Nothing was sent to SciPy.

<!-- images -->
| Typical images | Gaussian, sigma 1 | Gaussian, sigma 2 | Spline, order 3 | Uniform, size 5 |
|---|---:|---:|---:|---:|
| 1080 x 1920 `float32` | 3.19 to 3.31 | 3.00 to 3.13 | 3.82 to 4.15 | 2.68 to 2.86 |
| 1080 x 1920 `uint8` | 2.36 to 2.46 | 2.47 to 2.55 | 3.98 to 4.25 | 1.79 to 1.83 |
| 2000 x 2000 `float32` | 2.06 to 2.20 | 2.24 to 2.35 | 2.83 to 3.01 | 1.53 to 1.58 |
| 2000 x 2000 `float64` | 1.85 to 2.03 | – | 2.75 to 3.07 | 1.40 to 1.60 |
| 150 x 150 x 150 `float32` | 2.00 to 2.20 | – | 2.72 to 3.01 | 1.45 to 1.59 |
<!-- end of images -->

`float32` images of 1080 x 1920 gained more than those of 2000 x 2000. Their size is a likely reason. A row of 1920 takes 15 times 512 bytes, so the elements of a
column share 8 of the 64 sets of the first cache. A row of 2000 takes 125 cache lines, an odd number, and a column uses all sets.

**A bad case of the old code** is an image whose rows are a power of two apart. A column of 2048 x 2048 `float32` uses a single set. These gains are the largest, and they are not typical:

<!-- conflicts -->
| Bad case of the old code | Gaussian, sigma 1 | Gaussian, sigma 2 | Spline, order 3 | Uniform, size 5 |
|---|---:|---:|---:|---:|
| 2048 x 2048 `float32` | 5.23 to 6.21 | 4.51 to 5.33 | 5.86 to 6.09 | 5.05 to 6.18 |
| 160 x 160 x 160 `float32` | 3.31 to 3.88 | – | – | – |
<!-- end of conflicts -->

**Whole programs.** The first four run on a photograph of 512 x 512 pixels in `float64`. That is also such a size, so it flatters them. `rotate` and `zoom` by two gain little. They spend most of their time in the interpolation, which the patch leaves alone.

<!-- programs -->
| Program | Times faster |
|---|---:|
| `canny` of scikit-image, sigma 1 | 2.57 to 2.64 |
| `canny`, sigma 2 | 2.94 to 3.19 |
| `gaussian` of scikit-image | 4.49 to 4.81 |
| `structural_similarity` of scikit-image | 2.13 to 2.24 |
| `zoom` by one half, 1080 x 1920 | 1.78 to 1.86 |
| `rotate` by 30 degrees, 1080 x 1920 | 1.10 to 1.18 |
| `zoom` by two to 1080 x 1920 | 1.05 to 1.07 |
<!-- end of programs -->

**Small arrays gain nothing.** Fewer than 16 lines along an axis take the old code. Calls on 3 elements, 5 x 5 and 7 x 9 ran at 0.97 to 1.0 times the speed of the wheel, one of them up to 1.36 in single runs, and the slowest call of all, a single line of 100,000 `float32`
in `gaussian_filter`, at 0.965. One of the two controls below 0.95 is a real loss of our build and not of the patch: `minimum_filter1d` on 1 x 100,000 ran at 0.91 to 0.94 of the wheel's speed with the patch, and at 0.94 without it.
The other, `minimum_filter1d` on 64 x 64, had one run at 0.93 and others up to 1.04.

## Scope

Only three functions change: `correlate1d`, `uniform_filter1d` and the spline prefilter. Everything that is built on
them gains: `gaussian_filter`, `gaussian_filter1d`, `sobel`, `prewitt`, `gaussian_laplace`, `uniform_filter`, and the first step of `zoom`,
`rotate` and `map_coordinates` with order 2 to 5.

**All other filters keep SciPy's own code.** `minimum_filter1d`, `maximum_filter1d` and `generic_filter1d` use the same line buffer. Two
earlier versions changed that buffer for all, and [both lost](../benchmarks/ndimage-lines-plan.md#what-the-screens-changed) on small arrays. Now the
new copy functions stand beside the old ones. A fourth version lost on a complex image and on RGB images, and the plan tells why. [`unchanged.py`](../benchmarks/scipy_ndimage/unchanged.py) compares the machine code of every function with that
of the unpatched build. In our build 17 of the 21 are equal. Three are the ones above, and in the fourth, `geometric_transform`, only the
padding in front of a loop differs. The benchmark uses only calls of the equal ones as controls.
The tool does not follow a short jump into another function, reads a constant from the wrong place if the instruction has a byte behind the
address, and compares variables of other files by name only. It can miss a change of these kinds. An independent comparison of the disassembled objects of this build found no such change and gives the same functions.

**One limit.** Only full groups of 16 lines take the new code. Fewer lines, what is left over, and lines that do not fit in SciPy's
buffer (about 32,000 elements) take the old loops.

**Shared memory.** If an output overlaps its input in part, the result depends on how many lines SciPy reads before it writes the first one. The patch reads more lines at a time, up to the next multiple of 16. So it compares
the address ranges first, unless the whole array fits in the buffer. If the output shares memory with the weights, or with the input and is not the same array, it reads as many lines as SciPy does.

**Left on the table.** One long line could gain too, if `correlate1d` computed several outputs of a line at once. The third version did that. It is not in this patch.

## What is proved

Both proofs are about the loops as they stand in the C code. They use no law of arithmetic, so they hold for any rounding.

- **The whole exchange.** [`batch_eq`](../AsIf/Optimizations/LineBatch.lean) follows the loops of SciPy and of the patch: the copies in and out in any order, the ends of the lines in five modes, the three filters and the lines that
  are left over. Both leave the same array, for any number of lines, any length from 1 on and buffers of any size. Two things must hold: writing an output line changes no later input line, and the elements of the output are
  distinct places. That is proved for separate arrays and for an output that is the input.
- **The scans alone.** [`blocks_eq`](../AsIf/Optimizations/AccumulateLanes.lean) says for any operation and any element type that scans of many lanes, taken in blocks of lanes of any widths, write what one lane after the
  other writes, also in place.

**A condition on the compiler.** For each assignment the code of a group and that of a line must make the same choice: which of two NaNs is kept, and whether product and sum are fused. `fused_differs` in the same file shows a
result that changes otherwise. This is the reason for the two exceptions under [Findings](#findings), other NaNs and the last bits on a Mac.

**Not proved, only tested:**

- **An output that overlaps its input in part, or contains the weights.** `larger_buffer_differs` shows such an output, where a buffer for more lines gives another result. The patch then takes as many lines as SciPy, and
  `same_lines_eq` proves that this is enough if the elements of the output are distinct places. `ranges_apart` proves that the comparison of the addresses misses no shared byte. Only read and tested: that the C code
  follows these two models, that it gets SciPy's number of lines, and `_same_places`. The integers of the model do not overflow, those of the C code are `npy_intp`.
- The addresses of the lines in the array, the test for symmetric weights, and the compiled code.

The patch gets the first line that is left over from the function that filters the groups. The model computes it from the number of lines, which is the same number.

## Tests

`tests/ndimage_lines.py` compares every byte of the results with those of the wheel:

- **Random calls**: 13 types, 1 to 4 dimensions, all orders of axes, steps, offsets and byte orders, five modes and eight for splines, origins,
  symmetric, antisymmetric and other kernels, NaN, infinities, subnormals, and outputs of any type, also the input itself. The bytes around input and output must stay.
- **Every short line**: lengths 1 to 9 with sizes 1 to 14, all modes and all origins, 17 lines at a time along both axes. Splines of
  orders 2 to 5 with lengths 1 to 40 and all modes, and with length 1800 and an infinity in the middle. One set of random values each.
- **Long filters**: 8 to 60 weights, symmetric or antisymmetric with and without a middle weight, or neither, and Gaussians of sigma 2.2 to 7.5, on lines that are shorter and longer than the filter.
- **Shared memory**: input and output are two views of one array, each with its own steps, directions and start, or the weights are a part of the output. The patch must give today's result, also where that is not the
  result for a copy. An independent audit compared every byte of the buffer in more calls, also with large transposed arrays, and none differed but for a few in which the patch keeps another NaN. The same
  attack finds the error of an earlier version of this patch.

`--defects` plants 30 errors in the C code, one at a time, and each must be found. `--own` runs SciPy's own tests of `ndimage` on the patched
module. The same patch applies to SciPy's main branch at `37167666` and is compared with that source as well. The benchmark driver compares every
output again. These are samples, not a proof for all inputs.

## Findings

- **The patch can keep another NaN.** Where two different NaNs meet, the compiler decides which one is kept. In a run of random calls the patched module gave another NaN than the
  same source without the patch in some of them. All these inputs held two or more NaNs, or infinities of both signs. In the same run that unpatched source, built with another GCC 14, differed from the wheel about as often.
  A NaN stands in the same places in all three. The tests count such results and require all other bits to be equal.
- **Fused multiply-add.** AArch64 has an instruction for `a * b + c` that rounds once. SciPy sets `c_std=c17`, and in that mode GCC does not use it: SciPy's 1.18.1 wheel for Linux on Arm has none in
  this module, and its wheels for macOS on Arm have many. Clang fuses inside an expression in any mode. SciPy's loop over the weights of `correlate1d` is a sum in a fixed order. For the Apple M1 Clang 23 vectorizes
  it in steps of eight weights, and so does Apple's Clang 21.0.0. In these it multiplies, rounds, and adds one product after the other. In the wheel, from Apple's Clang 15.0.0, only the two loops for symmetric and
  antisymmetric weights have such steps, from 21 weights on. Only the weights that are left over take the fused instruction. For a generic AArch64
  processor it takes steps of four. So on a Mac today's own result depends on the number of weights, the compiler and its target. The loop over 16 lines fuses every product.
  Without the vectorizer, or with `-ffp-contract=off` for both, no element differed in a test of the loops for AArch64 in an emulator (Clang 23), nor with GCC 16. `-ffp-contract=off` in
  this function would give the Mac the bits of x86-64. That changes today's results as well, so the patch leaves it alone.
- **On x86-64 the compiler's mode decides.** The audit built both sources with fused instructions allowed. With Clang 23.1.5, Clang 18.1.8 and GCC 14.4.0 in SciPy's mode, `c17`, no bit changed in short lines,
  random calls and long filters. With GCC 14.4.0 in its own mode, `gnu17`, and `-march=x86-64-v3` the results differed in nearly half of the short lines, some of the random calls and nearly all long filters, because only the loops over 16 lines
  got fused instructions, as on the Mac. SciPy does not build in that mode, but someone who sets the flags by hand can.
- **An image can be mixed on a Mac.** The lines that do not fill a group of 16 take the old loop. With long filters equal rows of one image can then differ in the last bits.
- **Integers out of range.** C does not say what a double becomes in an integer type that cannot hold it. Vector code gave other values than the
  wheel, for example in `sobel` of an ordinary image into `uint8`. So integer outputs are converted one by one, as before.

## Prior art

The idea is standard. OpenCV and ITK filter columns many at a time, and OpenCV's `GaussianBlur` is faster still and gives other results.
In SciPy, [issue 27102](https://github.com/scipy/scipy/issues/27102) proposes the same tiles of 16 lines for another function, `distance_transform_edt`. We found no
proposal for these filters among SciPy's issues and pull requests. That does not show that there is none.

## Limits

- [SciPy PR 27355](https://github.com/scipy/scipy/pull/27355) (open) would change the results of `uniform_filter1d` with a compensated sum. If it is merged, "the same
  bits" refers to another function there. Lines side by side would still apply, and the gain would have to be measured again. The gaussian and the spline filter do not depend on it.
- One machine (Zen 5), one compiler (GCC 14, SSE2) and one thread. Other caches, MSVC and wider vectors are not measured. On Arm there is only the screen below.
- **On Apple silicon, one screen.** An Apple M5 with Apple's Clang 21.0.0, the same source with and without the patch, five rounds with three seeds, two link orders, in the same output. The images of 1080 x 1920 and larger ran 1.6 to 4.7 times as fast, `gaussian_filter` 1.6 to 4.0,
  `uniform_filter` 1.6 to 4.7 and `spline_filter` 2.7 to 3.9 times. Arrays with fewer than 16 lines along every axis stayed the same. **The machine was not quiet**: its load rose from 1.6 to 8.3 during the three minutes, from other processes.
  The unpatched code against itself gave 0.97 to 1.12. This decides nothing, and longer filters give [other bits](#findings) there.
- **A known loss there.** `uniform_filter1d` of size 3 along the rows of a 64 x 64 image ran at 0.92 to 0.95 times the old speed, 0.3 to 0.4 µs more for each call. SciPy's own wheel is slower than both: against it the same call ran 1.08 to 1.10 times as fast. On Zen 5 it gained in the screens.
  The new code runs about half as many instructions for each element, so no count of the work gives a limit that would keep the gain and avoid the loss.
- **Very short lines run slightly more instructions.** `spline_filter` of order 3 on an array of 3 `float32` runs a little more of them, a small part of that for the check for shared memory.
  At 100,000 elements there is no such difference. In the other calls counted, `gaussian_filter` and `uniform_filter` among them, it was smaller. This is a count on x86-64 and no timing.
- SciPy promises nothing for an output that overlaps its input in part. The patch keeps today's results in all calls tested. It does not cover an output whose own elements share memory, which only tricks like
  `as_strided` make.
- The buffer grows from 256 kB or one line to at most about 4 MB, 16 lines of 32,000 doubles.
- The patch adds 712 lines and removes 15.
