# Lines side by side in scipy.ndimage

[Patch](../benchmarks/scipy_ndimage/lines.patch) ·
[Proof of the exchange](../AsIf/Optimizations/AccumulateLanes.lean) ·
[Tests](../tests/ndimage_lines.py) ·
[Plan](../benchmarks/ndimage-lines-plan.md)

`gaussian_filter`, `uniform_filter` and `spline_filter` of SciPy can filter 16 neighbouring lines of an image at once and return the same bits, except which of two
different NaNs is kept. That holds in all [tests](#tests). All three get faster on ordinary images, `uniform_filter` the least.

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

**Status: tested, not yet timed in an official session.** The [plan](../benchmarks/ndimage-lines-plan.md) fixes the comparisons, the limits and what counts as a loss. The tables below are
empty until then. They will show how many times faster the calls are on one thread: the range of all 24 runs, against the wheel and against its source built here without the patch.

<!-- images -->
| Typical images | Gaussian, sigma 1 | Gaussian, sigma 2 | Spline, order 3 | Uniform, size 5 |
|---|---:|---:|---:|---:|
| 1080 x 1920 `float32` | … | … | … | … |
| 1080 x 1920 `uint8` | … | … | … | … |
| 2000 x 2000 `float32` | … | … | … | … |
| 2000 x 2000 `float64` | … | – | … | … |
| 150 x 150 x 150 `float32` | … | – | … | … |
<!-- end of images -->

In the screens `float32` images of 1080 x 1920 gained more than those of 2000 x 2000. Their size is a likely reason. A row of 1920 takes 15 times 512 bytes, so the elements of a
column share 8 of the 64 sets of the first cache. A row of 2000 takes 125 cache lines, an odd number, and a column uses all sets.

**A bad case of the old code** is an image whose rows are a power of two apart. A column of 2048 x 2048 `float32` uses a single set. These gains are the largest, and they are not typical:

<!-- conflicts -->
| Bad case of the old code | Gaussian, sigma 1 | Gaussian, sigma 2 | Spline, order 3 | Uniform, size 5 |
|---|---:|---:|---:|---:|
| 2048 x 2048 `float32` | … | … | … | … |
| 160 x 160 x 160 `float32` | … | – | – | – |
<!-- end of conflicts -->

**Whole programs.** The first four run on a photograph of 512 x 512 pixels in `float64`. That is also such a size, so it flatters them. `rotate` and `zoom` by two gained almost nothing in the
screens. They spend most of their time in the interpolation, which the patch leaves alone.

<!-- programs -->
| Program | Times faster |
|---|---:|
| `canny` of scikit-image, sigma 1 | … |
| `canny`, sigma 2 | … |
| `gaussian` of scikit-image | … |
| `structural_similarity` of scikit-image | … |
| `zoom` by one half, 1080 x 1920 | … |
| `rotate` by 30 degrees, 1080 x 1920 | … |
| `zoom` by two to 1080 x 1920 | … |
<!-- end of programs -->

**Small arrays.** Fewer than 16 lines along an axis take the old code. In the screens calls on 3 and 100 elements, 5 x 5 and 7 x 9 took the old time.

## Scope

Only three functions change: `correlate1d`, `uniform_filter1d` and the spline prefilter. Everything that is built on
them gains: `gaussian_filter`, `gaussian_filter1d`, `sobel`, `prewitt`, `gaussian_laplace`, `uniform_filter`, and the first step of `zoom`,
`rotate` and `map_coordinates` with order 2 to 5.

**All other filters keep SciPy's own code.** `minimum_filter1d`, `maximum_filter1d` and `generic_filter1d` use the same line buffer. Two
earlier versions changed that buffer for all, and [both lost](../benchmarks/ndimage-lines-plan.md#what-the-screens-changed) on small arrays. Now the
new copy functions stand beside the old ones. A fourth version lost on a complex image and on RGB images, and the plan tells why. [`unchanged.py`](../benchmarks/scipy_ndimage/unchanged.py) compares the machine code of every function with that
of the unpatched build. In our build 17 of the 21 are equal. Three are the ones above, and in the fourth, `geometric_transform`, only the
padding in front of a loop differs. The benchmark uses only calls of the equal ones as controls.

**One limit.** Only full groups of 16 lines take the new code. Fewer lines, what is left over, and lines that do not fit in SciPy's
buffer (about 32,000 elements) take the old loops.

**Left on the table.** One long line could gain too, if `correlate1d` computed several outputs of a line at once. The third version did that. It is not in this patch.

## What is proved

[`blocks_eq`](../AsIf/Optimizations/AccumulateLanes.lean) says for any operation and any element type that scans of many lanes, taken in
blocks of lanes of any widths, write what one lane after the other writes, also in place. No new proof was needed. It covers

- both passes of the spline filter, with `op(p, x) = x + z * p` and `op(p, x) = z * (p - x)`, in place,
- the running sum of the uniform filter, over the differences of the two ends of the window, and
- the sum for each output of `correlate1d` and the start sums, over their terms.

It does not cover the copies between array and buffer, the ends of the lines (`_extended_element` replaces a copy loop by a formula), the leftover
lines, or the compiled code. These are tested only.

## Tests

`tests/ndimage_lines.py` compares every byte of the results with those of the wheel:

- **Random calls**: 13 types, 1 to 4 dimensions, all orders of axes, steps, offsets and byte orders, five modes and eight for splines, origins,
  symmetric, antisymmetric and other kernels, NaN, infinities, subnormals, and outputs of any type, also the input itself. The bytes around input and output must stay.
- **Every short line**: lengths 1 to 9 with sizes 1 to 14, all modes and all origins, 17 lines at a time along both axes. Splines of
  orders 2 to 5 with lengths 1 to 40 and all modes. One set of random values each.
- **Overlap**: outputs that overlap the input in part. Where the wheel gives what it gives for a copy of the input, the patch must do so too.

`--defects` plants 21 errors in the C code, one at a time, and each must be found. `--own` runs SciPy's own tests of `ndimage` on the patched
module. The same patch applies to SciPy's main branch at `37167666` and is compared with that source as well. The benchmark driver compares every
output again. These are samples, not a proof for all inputs.

## Findings

- **The patch can keep another NaN.** Where two different NaNs meet, the compiler decides which one is kept. In a run of 24,000 random calls the patched module gave another NaN than the
  same source without the patch in 329. Of these inputs, 325 held two or more different NaNs, and 4 held infinities of both signs. In the same run that unpatched source, built with another GCC 14, differed from the wheel in 145 calls.
  A NaN stands in the same places in all three. The tests count such results and require all other bits to be equal.
- **Integers out of range.** C does not say what a double becomes in an integer type that cannot hold it. Vector code gave other values than the
  wheel, for example in `sobel` of an ordinary image into `uint8`. So integer outputs are converted one by one, as before.

## Prior art

The idea is standard. OpenCV and ITK filter columns many at a time, and OpenCV's `GaussianBlur` is faster still and gives other results.
In SciPy, [issue 27102](https://github.com/scipy/scipy/issues/27102) proposes the same tiles of 16 lines for another function, `distance_transform_edt`. We found no
proposal for these filters among SciPy's issues and pull requests. That does not show that there is none.

## Limits

- [SciPy PR 27355](https://github.com/scipy/scipy/pull/27355) (open) would change the results of `uniform_filter1d` with a compensated sum. If it is merged, "the same
  bits" refers to another function there. Lines side by side would still apply, and the gain would have to be measured again. The gaussian and the spline filter do not depend on it.
- One machine (Zen 5), one compiler (GCC 14, SSE2) and one thread. Arm, other caches, MSVC and wider vectors are not measured.
- Partly overlapping outputs are not something that SciPy promises. The patch keeps the results in all calls tested where they are right today.
- The buffer grows from 256 kB or one line to at most about 4 MB, 16 lines of 32,000 doubles.
- The patch adds 592 lines and removes 74.
