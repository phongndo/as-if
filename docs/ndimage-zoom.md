# Output pixels side by side in scipy.ndimage

[Patch](../benchmarks/scipy_zoom/lanes.patch) ·
[Proof of the exchange](../AsIf/Optimizations/AccumulateLanes.lean) ·
[Tests](../tests/ndimage_zoom.py) ·
[Plan](../benchmarks/ndimage-zoom-plan.md)

The patch computes several output pixels at once in `zoom`, `shift`,
`rotate`, `affine_transform` and `map_coordinates`. Output comparisons
on x86-64 exposed differences in NaN selection and out-of-range
`int64` conversion. If later calls read overlapping output, the
differences can spread to finite elements. The [sanitizer results](#findings)
also include undefined operations on extreme input strides, including
calls with a report only in the patched build.

Each output pixel is a sum over the input pixels around one point: 4 products for order 1 in an image, 16 for order 3, 64 for order 3 in a volume. SciPy computes one output pixel after the other. For each product it
looks up the type of the array, tests for the edge of the image and loops over the axes. Each addition waits for the one before it.

The patch does this for several output pixels in one loop:

- **`zoom` and `shift`: 8 output rows.** All pixels of a column use the same input columns and weights. The input elements of 8 rows lie side by side, multiplied by the weights of their rows, and neighbouring output
  columns share them.
- **`rotate`, `affine_transform` and `map_coordinates`: 64 output pixels.** Every point has its own weights and its own place in the input. The coordinates, weights and sums are computed in vectors. Only
  the input elements are fetched one by one.

```c
for (i = 0; i < columns; i++)
    for (j = 0; j <= order; j++)
        for (k = 0; k < 8; k++) {         /* one vector loop over the output rows */
            const double p = row[places[i] + j][k] * weights[i][j];
            sum[i][k] += p;
        }
```

The C code preserves the order of operations within each pixel and uses no intrinsics. The [exceptions](#findings) matter for NaNs and integer conversion.

<!-- headline -->
**Against SciPy 1.18.1 on one thread, 512 x 512 `float64`: `rotate` by 30 degrees with order 1 is 2.32 to 2.52 times as fast, `zoom` by 2 7.51 to 7.76 times with order 1 and 11.72 to 11.83 times with order 3 without the prefilter.**
<!-- end of headline -->

**All three primary comparisons passed.** The secondary target for cubic
rotation missed against the wheel. Its lowest 95% lower bound was 1.96×,
below the [target of 2×](../benchmarks/ndimage-zoom-plan.md). The two
one-dimensional zoom comparisons below 0.95× against the wheel also lost
with the unpatched build. The plan classifies those as build losses.

On 2026-12-24 [CPU 11](../benchmarks/evidence/ndimage-zoom-11.tar.gz) and
[CPU 14](../benchmarks/evidence/ndimage-zoom-14.tar.gz) of one Ryzen 9 9950X
ran 2,364 measurements of 30 paired blocks at
`274661fc2f4a256bf5aa9277f719d5683b23f6f0`. No part was repeated. Run
[`python3 -B benchmarks/ndimage_zoom_evidence.py --show`](../benchmarks/ndimage_zoom_evidence.py)
to check both baselines. The tables show the range of twelve single-threaded
speed ratios, first against the wheel of SciPy 1.18.1 and then against a local
build of SciPy's main branch.

<!-- against the wheel -->
| 512 x 512 `float64` | Order 1 | Order 3, no prefilter | Order 3 |
|---|---:|---:|---:|
| `zoom` by 2 | 7.51 to 7.76 | 11.72 to 11.83 | 5.15 to 5.61 |
| `zoom` by one half | 2.98 to 3.15 | 5.34 to 5.49 | – |
| `shift` by 2.5 | 5.48 to 5.65 | – | 2.39 to 2.52 |
| `rotate` by 30 degrees | 2.32 to 2.52 | – | 1.98 to 2.03 |
| `map_coordinates` | 2.25 to 2.32 | 2.60 to 2.64 | – |
<!-- end of against the wheel -->

The patch is made for SciPy's main branch, which is slower than the wheel in `rotate`, `affine_transform` and `map_coordinates` and in `zoom` of one or two lines, so the gain over it is larger there. That comes from the source of main, which is newer than the wheel's
and tests every coordinate: the source of 1.18.1, built in the same way, ran as fast as the wheel in an exploratory run.
<!-- main against the wheel -->
Without the patch the main branch runs `rotate` with order 1 at 0.89 to 0.93 times the speed of the wheel.
<!-- end of main against the wheel -->
We did not measure which change in main costs the time. The patch leaves the loop for a single line alone, so there `zoom` stays slower than in the wheel.

Against main:

<!-- against main -->
| 512 x 512 `float64` | Order 1 | Order 3, no prefilter | Order 3 |
|---|---:|---:|---:|
| `zoom` by 2 | 7.77 to 8.02 | 11.55 to 11.74 | 5.12 to 5.44 |
| `zoom` by one half | 3.08 to 3.25 | 5.25 to 5.38 | – |
| `shift` by 2.5 | 5.69 to 5.80 | – | 2.45 to 2.50 |
| `rotate` by 30 degrees | 2.63 to 2.88 | – | 2.11 to 2.14 |
| `map_coordinates` | 2.60 to 2.69 | 2.79 to 2.83 | – |
<!-- end of against main -->

<!-- second claim -->
`rotate` by 30 degrees with order 3 is 1.98 to 2.03 times as fast as the wheel and 2.11 to 2.14 times as fast as main. The plan had hoped for 2.
<!-- end of second claim -->

The prefilter of orders 2 to 5 is a step of its own, and this patch leaves it alone. [Another patch](ndimage-lines.md) makes it faster.

## Scope

`geometric_transform` keeps the old loop. So do small calls, `zoom` and `shift` of one-dimensional arrays, and calls whose output shares memory with an input. The plan [lists the limits](../benchmarks/ndimage-zoom-plan.md#where-the-old-loop-stays).

`skimage.transform.resize` calls `ndimage.zoom` and gains with it. **`rotate` and `warp` of scikit-image with order 1 and 3 have their own code and gain nothing.**

**Others are faster at order 1.** In exploratory runs on one thread `cv2.resize` was several times as fast as the patched `zoom`, and `cv2.warpAffine` several times as fast as the patched `rotate`. Their results differ from SciPy's in
the last bits, or more at the edges. For volumes in `float32` nnU-Net has its own `resize_order3`, which gives the bits of SciPy. The patched `zoom` was a little faster in the two sizes that we tried. No record repeats these runs, and they prove little.

## What is proved

[`blocks_eq`](../AsIf/Optimizations/AccumulateLanes.lean) says for any operation and any element type that scans of many lanes, taken in blocks of lanes of any widths, write what one lane after the other writes. A sum over the
products of an output pixel is such a scan, and the output pixels are the lanes. No new proof was needed. It does not cover how the patch finds the input elements and weights, the edges, the casts, or the compiled
code. These are tested only.

## Tests

`tests/ndimage_zoom.py` compares every byte with the same source built without the patch:

- **Random calls**: all types, 1 to 4 axes with orders 0 to 5 and 5 to 7 axes with orders 0 and 1, eight modes, `cval` with NaN and infinity, with and without prefilter, other strides, offsets and byte orders, coordinates far outside, on halves and not finite,
  and outputs of any type, also the input itself. The bytes around input and output must stay. After an error what was written before it must be equal too. Some inputs have an axis without elements, in the two modes where SciPy itself reads nothing then.
- **Closed pages**: other random calls, where the input, the output and the coordinates each begin right after a page that nobody may read, or end right before one. A read outside that changes no result ends the process.
- **Inputs without elements** at such a page, with every order. Only `constant` and `grid-constant`, because in the other modes SciPy itself reads outside of them.
- **Small sizes**: lines of 1 to 8 elements into 1 to 9, 31 to 33 and 127 to 129, all orders and modes, along both axes. Shifts, and points on halves and next to them.
- **Full buffers**: lines of 3000 elements that become 0.2 to 0.25 times as long, so that each output needs four or five new elements.
- **Shared memory**: `map_coordinates` writes into a row of its own coordinates, forwards and backwards. The other functions write into a view of their input with other steps, directions and start, or over their own matrix.
  `zoom`, `shift`, `affine_transform` and `map_coordinates` also write into outputs whose own elements share memory, and into some that only look so. The function that finds them is, word for word, that of the patch for [morphology](morphology-bits.md).
- **Casts**: numbers that an output type cannot hold or only just, into rows forwards, backwards and with gaps, also against the wheel.

- **Extreme strides**: 1800 calls have an axis of length 1 with the smallest or largest `int64`, 2^62, 7 * 2^59, or the stride of a slice in steps of 2^60, in the input, the output or the coordinates.
- **Which loop ran**, on x86-64 only: a call that falls back to the old loop has the right bytes and is slow. 624 ordinary calls of all functions, input types and orders write a number above 2^63 into `int64`, which the two loops store differently. Each must take the new one.

`--defects` plants 59 errors in the C code, one at a time, and each must be found. `--sanitize` runs the checks with GCC's sanitizer of undefined behaviour, and plants five errors that must be noticed. For an extreme stride it accepts only what it reports for SciPy too, in the same call and from the same line, and for the input also eight places in the new loops that the test lists. If one of these is not reported any more, the test fails as well. `--own` runs SciPy's own tests of these functions on the patched module. These are samples, not a proof for all inputs. The counts below are from `--calls 20000`, which draws the same calls each time.

## Findings

**Extreme input strides remain a correctness limit.** With GCC 14.4.0,
[`--sanitize`](../tests/ndimage_zoom.py) reported overflow in 346 of 1,800
extreme-stride calls with the patch. In 30 of those calls the unpatched
build had no report. Output comparisons alone would miss this. The test
checks the known reports by location and type. Passing that test still leaves
undefined C operations for those inputs. Resolve them before proposing the
patch upstream.

- **`int64` output of 2^63 or more.** C does not say what a double becomes in an integer type that cannot hold it. SciPy clamps before the cast, but the largest `int64` is no double, and its nearest one is 2^63. So the cast of
  every larger value is undefined. This happens only if the output is `int64` or `longlong`, asked for or taken from the input, and an interpolated value or `cval` does not fit. All other elements are equal, except as said under *Output in the memory of the input*.

  | | Above 2^63 | Exactly 2^63 |
  |---|---:|---:|
  | Wheel of 1.18.1 | 9223372036854775807 | -9223372036854775808 |
  | SciPy main, built here with GCC 14 | -9223372036854775808 | -9223372036854775808 |
  | The same with the patch | 9223372036854775807 | -9223372036854775808 |

  The patch compares first and writes what the wheel gives today for the same double. The tests count such calls and check the double behind every element that differs.
  In 2,352 of 120,000 random calls the patch wrote the largest `int64` where the same source without it wrote the smallest, and all other elements were equal. The test looked at the double behind every
  element that differed. It was the same in both, and 2^63 or more.
- **Two more casts that C leaves open.** The largest `uint64` is no double either, so SciPy casts 2^64, which does not fit. And it casts to `bool` without a clamp, so every value outside of the range of a byte is undefined there. The patch has the same two casts. On x86-64
  they gave the same bytes as SciPy main in all tests, and as the wheel in the test of casts. On AArch64 the cast of one number and that of a vector can give different results, so this is said for x86-64 only.
- **NaN.** Where two different NaNs meet, the compiler decides which one is kept. In 1,612 of the same 120,000 calls the patch kept another NaN than the source without it. A NaN stands in the same places in both.
- **Output in the memory of the input.** `rotate` with more than two axes calls the C code once for each plane, and a complex input takes one call for the real and one for the imaginary parts.
  If the output lies in the memory of the input, a later call can read what an earlier one wrote. Then the differences above spread, and other elements differ too, also finite ones.
- **Fused multiply-add.** SciPy sets `c_std=c17`. In that mode GCC never fuses, and Clang only inside of one expression. The old code has product and sum in two statements, and the patch keeps them so. `tests/ndimage_zoom.py --fused` builds both sources with Clang
  and compares them. With Clang 23.1.5 none of 120,000 random calls differed apart from the two exceptions above, neither plain nor with `-mfma`. The same run plants an error, product and sum of `zoom` in one expression. With `-mfma` 1,093 of 20,000 calls then differed.
- **The wheel can crash.** `shift` of 1.18.1 by 1e17 crashed here. SciPy's main branch has [repaired](https://github.com/scipy/scipy/commit/4a2df90a15) that, and this patch is made for main.

## Prior art

Computing several outputs side by side is standard. OpenCV, PyTorch and others do it for order 1. For the same bits as SciPy we know nnU-Net's `resize_order3` for `float32` volumes. [PR 25441](https://github.com/scipy/scipy/pull/25441) proposed fast
paths for `zoom` with orders 1 and 3. Its author closed it, and it was not refused for its idea. We found no other proposal among SciPy's issues and pull requests. That does not show that there is none.

## Limits

- One machine (Zen 5), one compiler (GCC 14, SSE2) and one thread. Other caches, MSVC, Arm and wider vectors are not measured.
- A call needs about 40 kB more memory for its buffers. For `zoom` and `shift` there are also tables that grow with the length of an output line.
- SciPy itself, the wheel and main alike, can crash with an input without elements in the modes other than `constant` and `grid-constant`, because it takes a length of 0 for one of 1. One such call is `map_coordinates(np.zeros((65536, 8))[5:5], np.zeros((2, 4)), order=1, mode="nearest")`. The patch leaves these calls to the old loop and does not repair them.
- The patch adds 1005 lines, 979 of them in two new files.
- An axis of length 1 may have any stride, even one that `as_strided` or a slice like `x[:, ::2**60]` made extreme. SciPy multiplies the stride of such an axis of the input, which can overflow, and C leaves that open. The patch computes with it too, partly as a pointer, so it can overflow where SciPy's integers do not. No result was wrong in our calls. For the output and the coordinates it takes 0. The next step is to take 0 for the input as well, where SciPy fills `istrides` and in the new loops.
