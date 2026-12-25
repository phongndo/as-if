# Images packed into bits in scipy.ndimage

[Patch](../benchmarks/scipy_ndimage/bits.patch) ·
[Small patch below it](../benchmarks/scipy_ndimage/documented.patch) ·
[Tests](../tests/morphology_bits.py) ·
[Plan](../benchmarks/morphology-bits-plan.md)

`binary_erosion` and `binary_dilation` of SciPy look at one element of the image after the other, and for each one at the elements around it. The results are only true or false. So the image can be
packed into bits, 64 elements in one word, and the same result comes from a few shifts and ANDs of whole words. The patch does this for any number of dimensions, any structure, masks and iterations.
It returns the same bytes in all [tests](#tests), with two exceptions: for [huge strides](#huge-strides) SciPy is wrong, and with more than one iteration results [can differ](#limits) if the elements of the output share memory with each other, as only tricks like `as_strided` make. Images of fewer than 64 elements, and those whose axes are all shorter than 8, keep the old loop for one iteration. There the setup for bits costs more than it saves, or nearly as much.

**All six primary comparisons passed.** On 512 × 512 images of blobs, a disk of
radius five made erosion **59.70–61.01×** as fast as the faster SciPy baseline.
[OpenCV](#what-a-user-can-do-today) already handles this case well. The patch
took 0.235–0.237 ns per element and OpenCV took 0.470–0.478. With the default
structure on images of the same size, OpenCV won. In the worst of the seven
expected losses, erosion of an all-false array with twelve short axes ran at
0.33–0.34× the speed of the faster SciPy baseline.

The [plan](../benchmarks/morphology-bits-plan.md) set each limit before timing.
On 2026-12-24 [CPU 11](../benchmarks/evidence/morphology-bits-11.tar.gz) and
[CPU 14](../benchmarks/evidence/morphology-bits-14.tar.gz) of one Ryzen 9 9950X
ran the two sessions at `05e0b2851e3446e869baa5591ee4d79e07c0fed5`.
The [reader](../benchmarks/morphology_bits_evidence.py) checks 5,352 runs
of 30 paired blocks each. No part was repeated. Run
`python3 -B benchmarks/morphology_bits_evidence.py --show` for the complete
comparisons, including controls and lower confidence bounds. These are
single-threaded calls. The C implementation has sample tests and no proof
covering its machine code.

**Two baselines.** One is the wheel of SciPy 1.18.1. The other one is called `again`: the C code of SciPy's main branch **with the [small patch](#the-small-patch)**, built here. Only that one shows what `bits.patch` alone does.
**Every gain is that against the faster one of the two**, run by run: the range of 12 runs on one thread.
Each comparison goes through many inputs in turn, as many as make 64 MiB or 256, because a single small image teaches the processor the old code. The [plan](../benchmarks/morphology-bits-plan.md#workloads) says where they differ only in their place.

<!-- baselines -->
`again` is slower than the wheel in 27 of the 176 comparisons. The lowest median is 0.75 times the speed of the wheel (`erosion-512x512-blobs-i4`).
<!-- end of baselines -->

`again` can need more work than the wheel for two reasons:

- **SciPy's main branch.** What it has on top of 1.18.1 costs instructions when holes are filled along one long path.
- **The small patch.** It costs a little in calls with a mask or with an output from the caller.

The build is not one of them. All modules here are compiled and linked with the options of SciPy's own release, and the C code of 1.18.1 built this way needs about as many instructions as the wheel. [Earlier builds](../benchmarks/morphology-bits-plan.md#changes-after-a-review) had more options and were slower.

The small patch alone in instructions, with SciPy's main branch without a patch as 1. These counts repeat, but they are not times. They come from [this record](../benchmarks/evidence/morphology-bits-counts.json), which `tests/morphology_bits.py --count` checks:

<!-- costs -->
| Call | The wheel | With the small patch alone | With both patches |
|---|---:|---:|---:|
| 1 x 1, erosion, cross given | 1.00 | 0.95 | 0.95 |
| 1 x 1, erosion, cross and output given | 1.00 | 1.03 | 1.03 |
| 1 x 1, filling holes | 1.00 | 1.04 | 0.38 |
| 64 x 64, filling holes, all true | 1.00 | 1.04 | 0.16 |
| 512 x 512, filling holes | 1.00 | 1.02 | 0.04 |
| 512 x 512, filling holes, one path along the rows | 0.87 | 0.92 | 0.01 |
| 512 x 512, propagation | 1.01 | 1.02 | 0.05 |
| 512 x 512, 200 dilations with a mask | 1.00 | 1.03 | 0.05 |
| 512 x 512, dilation | 1.01 | 1.00 | 0.06 |
| 4 x 4 x 4 x 4 x 4, erosion along the last axis | 1.01 | 0.98 | 1.00 |
| Ten axes of 2, 2 erosions along the last axis | 1.00 | 0.99 | 1.66 |
| 512 x 512, steep stripes, 21 x 1, until nothing changes | 1.01 | 1.00 | 1.24 |
<!-- end of costs -->

**Not all of it comes from bits.** `bits.patch` also keeps the default structure from one call to the next, and reflects the structure of a dilation in C. On small images that is a large part of the gain:

<!-- kept -->
At 16 x 16 an erosion with the default structure is 2.95 to 3.07 times faster, and the same erosion with this structure given by the caller 1.65 to 1.70 times. A dilation with it is 2.04 to 2.10 times faster. Filling holes at 1 x 1, where there is nothing to pack, is 2.69 to 2.75 times faster.
<!-- end of kept -->

To keep the structure takes a few lines of Python (`_default_structure` in the patch). **They could go to SciPy alone, and first.** In the table "given" is a structure from the caller, and in the other columns SciPy makes it:

<!-- images -->
| Image | Erosion | Erosion, cross given | Erosion, full 3 x 3 given | Erosion, disk of radius 5 given | Filling holes |
|---|---:|---:|---:|---:|---:|
| 1 x 1, noise | 2.55 to 2.62 | 0.99 to 1.01 | 0.99 to 1.01 | – | 2.69 to 2.75 |
| 8 x 8, noise | 2.50 to 2.58 | 1.10 to 1.12 | 1.15 to 1.17 | – | 3.08 to 3.15 |
| 16 x 16, noise | 2.95 to 3.07 | 1.65 to 1.70 | 1.73 to 1.77 | – | 3.67 to 3.75 |
| 32 x 32, noise | – | 3.58 to 3.68 | 3.72 to 3.79 | – | – |
| 64 x 64, blobs | 7.25 to 7.53 | – | 7.12 to 7.43 | – | 7.80 to 7.89 |
| 512 x 512, noise | 37 to 38 | – | – | 36 to 37 | 38 to 39 |
| 512 x 512, blobs | 15 to 16 | – | 19 to 20 | 60 to 61 | 18 to 18 |
| 2048 x 2048, blobs | 16 to 18 | – | – | – | 20 to 21 |
| 128 x 128 x 128, blobs | 19 to 20 | – | – | – | 12 to 13 |
<!-- end of images -->

<!-- primary -->
In 6 of the 6 primary comparisons of the plan the 95% interval of every run lies above the limit that was set before.
<!-- end of primary -->

<!-- repeated -->
**A loop that times one small image shows less.** For a dilation with a full 3 x 3 on noise of 64 x 64 the patch is 9.84 to 10.01 times faster if 256 images take turns, as when a program filters one image after another. If the same image is repeated it is 3.75 to 3.93 times faster, because the processor then knows the branches of the old code by heart. That is the number for a single image in a loop.
<!-- end of repeated -->

**Where little is gained.** One case of each kind, chosen before the sessions:

<!-- least -->
| Image and call | Times faster |
|---|---:|
| 8 x 8, erosion, cross given by the caller | 1.10 to 1.12 |
| 1 x 1, erosion, cross and output given | 0.98 to 0.99 |
| 1 x 1, erosion, cross given by the caller | 0.99 to 1.01 |
| 512 x 512, erosion, `x.T` in place of `x` | 1.69 to 1.87 |
| 100,000 x 2, erosion | 9.36 to 9.63 |
| 512 x 512, 5 erosions, blobs | 5.63 to 6.06 |
| 512 x 512, filling holes, one path across the rows | 6.29 to 6.44 |
| 512 x 512, steep stripes, structure of 21 x 1, 3 erosions | 5.69 to 5.74 |
| The same, 10 erosions | 2.01 to 2.05 |
| The same, until nothing changes | 1.00 to 1.01 |
| 4 x 4 x 4 x 4 x 4, erosion along the last axis | 0.98 to 0.99 |
| Ten axes of 2, erosion along the last axis | 0.97 to 1.00 |
| The same, 2 erosions | 0.56 to 0.57 |
| Twelve axes of 2, until nothing changes | 0.33 to 0.34 |
| Seven axes of 3, until nothing changes | 0.54 to 0.55 |
| 8 x 4 x 4 x 4 x 4, erosion along the last axis | 0.80 to 0.80 |
| 9 x 9 x 9 x 9, erosion along the last axis | 0.84 to 0.84 |
| 8 x 8 x 7, all false, erosion | 2.21 to 2.27 |
| The same with a structure of 1 x 1 x 3 | 0.86 to 0.87 |
| 9 x 9 x 9, all false, erosion | 2.16 to 2.21 |
| The same with a structure of 3 x 1 x 1 | 0.91 to 0.93 |
| 2048 x 2048, erosion, all memory new | 16 to 18 |
| Distance between two surfaces in 64 x 64 x 64 | 1.10 to 1.12 |
<!-- end of least -->

The eight comparisons with the lowest gains, whatever their kind. The [list of comparisons](../benchmarks/morphology_bits_cells.py) explains the names:

<!-- lowest -->
| Comparison | Times faster |
|---|---:|
| `erosion-last-axis-until-2x2x2x2x2x2x2x2x2x2x2x2-false` | 0.33 to 0.34 |
| `erosion-last-axis-until-3x3x3x3x3x3x3-false` | 0.54 to 0.55 |
| `erosion-last-axis-2-2x2x2x2x2x2x2x2x2x2-false` | 0.56 to 0.57 |
| `erosion-last-axis-8x4x4x4x4-false` | 0.80 to 0.80 |
| `erosion-last-axis-9x9x9x9-false` | 0.84 to 0.84 |
| `erosion-1x1x3-8x8x7-false` | 0.86 to 0.87 |
| `erosion-3x1x1-9x9x9-false` | 0.91 to 0.93 |
| `erosion-last-axis-2x2x2x2x2x2x2x2x2x2-false` | 0.97 to 1.00 |
<!-- end of lowest -->

**Every loss**, that is every comparison with a run below 0.95 times the speed of a baseline:

<!-- losses -->
| Comparison | Against | Times faster | Why it does not block |
|---|---:|---:|---:|
| `erosion-last-axis-2-2x2x2x2x2x2x2x2x2x2-false` | the faster one | 0.56 to 0.57 | The plan names it, with a lower limit of its own |
| `erosion-last-axis-until-2x2x2x2x2x2x2x2x2x2x2x2-false` | the faster one | 0.33 to 0.34 | The plan names it, with a lower limit of its own |
| `erosion-last-axis-until-3x3x3x3x3x3x3-false` | the faster one | 0.54 to 0.55 | The plan names it, with a lower limit of its own |
| `erosion-last-axis-8x4x4x4x4-false` | the faster one | 0.80 to 0.80 | The plan names it, with a lower limit of its own |
| `erosion-last-axis-9x9x9x9-false` | the faster one | 0.84 to 0.84 | The plan names it, with a lower limit of its own |
| `erosion-1x1x3-8x8x7-false` | the faster one | 0.86 to 0.87 | The plan names it, with a lower limit of its own |
| `erosion-3x1x1-9x9x9-false` | the faster one | 0.91 to 0.93 | The plan names it, with a lower limit of its own |
<!-- end of losses -->

- **Very small images with a structure from the caller** have nothing to gain in one erosion: it runs the old loop below 64 elements. What the default structure or a dilation gains there does not come from bits.
- **Images whose axes are all shorter than 8**, at any number of elements, run as today for one iteration. Lines of so few elements can cost more than they save. The limit was chosen from instruction counts, and the plan [has them](../benchmarks/morphology-bits-plan.md#changes-after-a-review). The smallest images above it in the comparisons are 8 x 8 and 8 x 8 x 7, also all false for erosions and all true for dilations.
- **Arrays of many dimensions that are all shorter than about ten can get much slower.** This matters to programs with such arrays, not to those with ordinary images or volumes, whose axes are longer. Two kinds of calls lose, with a structure of few elements such as three in a line:
  - *Several iterations if all axes are very short.* In the table above are ten and twelve axes of 2 and seven axes of 3. **The row with twelve axes is not the worst case.** The loss grows with every further axis: with thirteen axes of 2 we saw a larger one than any in the table, and we know no end of it.
  - *One iteration if the longest axis has 8, 9 or 10 elements.* That is just above the limit for the old loop. In the table are 8 x 4^4 and 9^4.

  An erosion loses most on an image that is all false, and a dilation on one that is all true, with one iteration too: the old loop stops there at the first neighbor. The old loop would be the right one for these calls. The patch no longer has it for several iterations, and for one iteration its limit does not reach them.
  These are [expected losses](../benchmarks/morphology-bits-plan.md#decisions), and the plan says [how we chose them](../benchmarks/morphology-bits-plan.md#changes-after-a-review) and what we saw at thirteen axes.
- **Very small images and volumes can get a little slower.** One erosion of an array that is all false, with a longest axis of 8 to about 13 elements, sets up the bits for nothing if the structure has one element or three along one axis: the old loop would stop at the first neighbor. The table above has 8 x 8 x 7 with a structure of 1 x 1 x 3 and 9 x 9 x 9 with 3 x 1 x 1. Each call loses less than a microsecond.
  These are expected losses too. With the default structure we saw no loss on these volumes, and the table has both with it as well. A higher limit for the old loop would not remove such losses but move them, and [the plan says why](../benchmarks/morphology-bits-plan.md#changes-after-a-review).
- **An output given by the caller at 1 x 1** may be slower than with the wheel, because the small patch also checks the structure for shared memory. This is an expected loss too.
- **A tall structure until nothing changes can be slower than today.** In the case of the table each round moves the edges of steep stripes by a few elements. The structure of 21 x 1 has no two elements side by side in a line, so each word that changed costs 21 steps, even if only a few of its bits did.
  With few iterations it does less of that. The [plan](../benchmarks/morphology-bits-plan.md#decisions) names this loss before the sessions.
- **`x.T` in place of `x`**: the image then lies in memory by columns and the new result by rows. So the bits of one of the two are gathered or spread over many cache lines, one line for each element.
- **A program** gains only what the binary functions take of it. The distance between two surfaces also needs `distance_transform_edt`, which stays as it is.

**Memory.** Peak of one call with its output, in bytes for each element of a `bool` image, the median of three processes. The [record](../benchmarks/evidence/morphology-bits-memory.json) also has SciPy's main branch without a patch, and `tests/morphology_bits.py --memory` measures it again:

<!-- memory -->
| Call | Today, the wheel | With the small patch alone | With both patches |
|---|---:|---:|---:|
| One erosion, 4096 x 4096 | 0.92 | 0.93 | 1.45 |
| Filling holes, 4096 x 4096 | 2.95 | 2.95 | 2.44 |
| Filling holes, 256 x 256 x 256 | 3.20 | 3.25 | 2.52 |
| One erosion, 512 x 512, structure of 101 x 101 | 3,174.94 | 3,175.25 | 2.28 |
| One erosion, 7 x 7 x 7 x 7, structure of the same size | 18,973.64 | 18,908.81 | 18,784.28 |
<!-- end of memory -->

**One plain erosion needs half a byte more for each element**, if the sides of the image are long against the structure. The margin around each axis takes bits too, so with short sides it is more. Filling holes needs less. The small patch alone needs as much as SciPy's main branch, within the spread of the three processes.
Large structures need far less: today SciPy makes a table with an entry for each element of the structure and each place near a border, which
[issue 17856](https://github.com/scipy/scipy/issues/17856) reports as "huge memory consumption". **Not so if all axes of the image are shorter than 8** and there is one iteration. Then SciPy's loop runs, and its table is as large as today. For an image of five axes of 7 with a structure of the same size that is 7^5 x 7^5 numbers of 8 bytes, or 2.1 GiB.

## What a user can do today

OpenCV has an erosion of its own, which works on bytes with vector instructions. For a `bool` image `x` of two dimensions this gives the same result:

```python
kernel = np.array([[0, 1, 0], [1, 1, 1], [0, 1, 0]], np.uint8)
y = cv2.erode(x.view(np.uint8), kernel, borderType=cv2.BORDER_CONSTANT, borderValue=0).view(bool)
```

Times in ns for each element, one thread. The table says which is faster where:

<!-- elsewhere -->
| Image and call | Library | Its time | This patch |
|---|---:|---:|---:|
| 16 x 16, erosion, cross given | OpenCV 5.1.0 | 5.369 to 5.465 | 10.036 to 10.275 |
| 64 x 64, erosion | OpenCV 5.1.0 | 0.486 to 0.509 | 0.800 to 0.826 |
| 64 x 64, erosion | scikit-image 0.26.0 | 6.698 to 7.049 | 0.806 to 0.836 |
| 64 x 64, filling holes | fill_voids 2.1.2 | 2.055 to 2.103 | 1.949 to 1.992 |
| 512 x 512, erosion | OpenCV 5.1.0 | 0.081 to 0.097 | 0.202 to 0.204 |
| 512 x 512, erosion | scikit-image 0.26.0 | 3.359 to 3.491 | 0.205 to 0.210 |
| 512 x 512, erosion, disk of radius 5 | OpenCV 5.1.0 | 0.470 to 0.478 | 0.235 to 0.237 |
| 512 x 512, erosion, disk of radius 5 | scikit-image 0.26.0 | 41.205 to 43.082 | 0.237 to 0.241 |
| 512 x 512, 5 erosions | OpenCV 5.1.0 | 0.271 to 0.295 | 0.725 to 0.741 |
| 512 x 512, filling holes | fill_voids 2.1.2 | 1.186 to 1.257 | 0.435 to 0.444 |
| 2048 x 2048, erosion | OpenCV 5.1.0 | 0.063 to 0.066 | 0.189 to 0.189 |
| 128 x 128 x 128, filling holes | fill_voids 2.1.2 | 4.713 to 6.505 | 0.935 to 0.954 |
<!-- end of elsewhere -->

- OpenCV picks its instructions for the CPU that it runs on. It has no masks, only two dimensions and no "until nothing changes". SciPy's wheel is for plain x86-64.
- `fill_voids` fills holes in two and three dimensions, with the default structure only.
  **Version 2.1.2 with its default options also fills background that is open to the border, in some volumes.** The comparison at 128 x 128 x 128 leaves such volumes out for this library only, and the record of the sessions names them. The smallest case that we cut out of one, input 6 of seed 11, has three false elements:

  ```python
  x = np.ones((11, 112, 4), bool)
  x[0, 0, 2] = x[0, 111, 1] = x[10, 0, 1] = False
  fill_voids.fill(x)[0, 0, 2]  # filled, although all three lie on the border
  ```

  SciPy fills none of them, before and after the patch.
- The binary functions of scikit-image call those of SciPy. It [deprecated them](https://github.com/scikit-image/scikit-image/pull/7665) in favour of its grey ones, which it found to be faster.

**Who calls these functions.** [nnU-Net](https://github.com/MIC-DKFZ/nnUNet) fills the holes in the mask of every scan. [MONAI](https://github.com/Project-MONAI/MONAI) erodes both segmentations for each surface distance and dilates until nothing changes to fill holes. nilearn erodes and
dilates brain masks. An open issue of 2021, [`binary_dilation` is very slow](https://github.com/scipy/scipy/issues/13991), asks for this.

## How it works

1. **One long string of bits.** Each axis gets a margin as wide as the structure reaches, filled with the value of the border. Then an element of the structure is one distance in the string, in any number of dimensions, and no
   border needs code of its own. The erosion is the AND of the string shifted by all distances. A dilation is the erosion of the inverted image with the reflected structure.
2. **Runs.** Elements of the structure that follow each other in the string form a run. The AND over a run of length n takes about log2(n) shifts, and all runs of the same length share them. The disk of radius 5 has 81 elements in 11 runs of 4 lengths.
3. **Iterations** look only at words that just changed, as SciPy does today with single elements. If the call runs until nothing changes, a change also runs through its whole word at once.
4. **Packing** turns 64 bytes into a word by one transposition of a matrix of 8 x 8 bits, and back. On big-endian machines a plain loop takes single bytes.
5. **Small images and short lines.** Below 64 elements, or if all axes are shorter than 8, one iteration runs SciPy's loop over single elements. So it does if elements of the output [share memory](#limits), because this loop writes in the order of the array and the new one along any axis. When Python repeats one iteration, the next step reads that output, so the same holds for the image. If all its strides are 0, SciPy's table of neighbors is wrong, and the old loop keeps that. The plan says how the [first](../benchmarks/morphology-bits-plan.md#a-change-before-the-first-session) and the [second](../benchmarks/morphology-bits-plan.md#changes-after-a-review) limit were chosen.

It is plain C without intrinsics. The patch adds 685 lines and removes 503: the lists of coordinates and the second function `binary_erosion2` are gone. The loop over single elements stays, so there are two ways to compute one erosion, and both need tests.

## The small patch

Seven kinds of calls change their answer through `documented.patch`. On top of it `bits.patch` changes only calls with [huge strides](#huge-strides), and calls with more than one iteration and an output whose own elements [share memory](#limits). A reviewer can take or refuse its five hunks of code one by one. The last two are only about errors. A sixth hunk adds two tests to SciPy's `test_morphology.py`: one runs the crash below, one calls the functions with `axes=-1`.

| Hunk | Calls that change | Today | With the patch | Why today's answer is an error |
|---|---|---|---|---|
| 1 | The output shares memory with the mask or the structure | They are overwritten before they are read again. Some calls never end | The result of separate arrays | The code already protects the input from an output that overlaps it. The documentation says nothing about these two |
| 1 | `iterations` other than 1 with a mask, `float32` or `float64` as output | Wrong truth values, because a function handles the output as bytes | The right values | One iteration gives the right values, and the documentation names no limit for the type |
| 2 | `iterations` other than 1, a mask with values like 0.5, 256 or NaN, which are true but 0 as `int8` | Later iterations take these elements as outside the mask | They are inside the mask | The documentation says that elements with a true value are modified |
| 2 | `iterations` other than 1, a mask of type `int8` | The array of the caller is overwritten | It stays | A mask is an input |
| 3 | `binary_dilation`, `binary_opening`, `binary_closing`, `binary_propagation` and `binary_fill_holes` with two or more `axes`, but not all, that are not in ascending order, and a structure with an even side | Wrong results, and some calls crash the interpreter | The result that the same structure and origin give when they are written out for all axes | The crash, and `binary_erosion` reads the same arguments in this way |
| 4 | `binary_dilation` and what is built on it, with a structure of fewer dimensions than the image | `IndexError: tuple index out of range` | The `RuntimeError` that `binary_erosion` gives | The function that both call checks for this case. `binary_dilation` fails before it gets there |
| 5 | An output of an unsupported type that NumPy has to copy, such as `float16` in the other byte order | No error and an untouched output, or a `SystemError` | The `RuntimeError` of other such calls | The comment above `NI_ObjectToOutputArray` in SciPy asks for the missing step |

In the first four `brute_force=True` or separate arrays already give the documented answer today.
**Hunk 3 is a bug of its own, worth a report to SciPy even without the speed.** This call ends the interpreter in SciPy 1.18.1. We found no report of it:

```python
ndimage.binary_dilation(np.ones((6, 7, 5), bool), np.ones((1, 4), bool), axes=(2, 0))
```

What `axes` and `origin` mean stays as it is today:

- The dimensions of the structure lie along the axes **in ascending order**, whatever the order in the call. A structure of 1 x 3 with `axes=(2, 0)` has its 3 along axis 2, as with `axes=(0, 2)`.
- `origin=(a, b)` with `axes=(2, 0)` moves the result by `a` along axis 2 and by `b` along axis 0. So the origin follows the order in the call and the structure does not. If the call names **all** axes, `origin[i]` belongs to axis `i` in any order.
- A dilation with an even side needs one step more along the axis of that side. SciPy looks up the sides in the order of the origin, so with descending axes this step goes to the wrong axis. Hunk 3 corrects only this step. No result with odd sides changes, and none of an erosion.

## Huge strides

SciPy marks a neighbor outside of the image by a number: the longest side times the largest stride, plus 1. If the product does not fit into 64 bits, this number can be the distance of a real neighbor. SciPy then takes an element inside the image for one outside:

```python
x = np.lib.stride_tricks.as_strided(np.ones((1, 64), bool), (1, 64), (2**58, 1))
ndimage.binary_erosion(x, np.ones((1, 3), bool))  # all false. Only the two ends should be
```

Bits need no such mark, so the patched code gives the right answer here. Images that keep the [old loop](#how-it-works) are still wrong in the same way. In practice an axis of length 1 with a made-up stride does this. By our reading of the code an image of 2 x 2^32 elements would do it too. We have not run one.

## Tests

`tests/morphology_bits.py` keeps all arrays of a call in one buffer and compares the result, the error and every byte of that buffer:

- **Random calls** of all seven functions: 0 to 6 dimensions, 13 types and three that are refused, all orders of axes, steps, offsets and byte orders, structures of any shape up to 257 in a line and also as large as the image, origins, `axes` in any order, borders, masks,
  `brute_force`, 1 to 70 iterations and until nothing changes, and outputs that are the input, the mask or the structure, or overlap them.
- **A slow reference** in Python for the small calls, written from SciPy's documentation. Only the center of a structure with an even side is taken from what SciPy does, since the documentation does not say where it lies.
- **Lines** of 65 to 130 elements as structures, with a single false element at every place. Random calls rarely have such a structure.
- **Axes**: every order of one, two or three axes of a volume, positive, negative and mixed, with all sides up to 3 and all origins (for three axes only the lowest and the highest). All seven functions run, some of them also with 2 iterations or until nothing changes, and must
  give what they give for the same call written out for all axes. The first generator of random calls drew only axes from 0 up, in ascending order. That hid an error of an earlier version of this patch, with one negative axis, and the crash of hunk 3 in today's code.
- **Wrong and unusual arguments**, one at a time. A call with two wrong arguments may name the other one, because a dilation now makes its checks in the order of an erosion.
- **SciPy itself**: main without any patch and the wheel, for all calls that `documented.patch` leaves alone. For the wheel also without the calls that main has repaired.
- **Shared memory**: input, output, mask and structure as views of one small buffer, each with its own strides, gaps, signs and order of axes, so that they meet in part. Also chosen cases, such as rows 14 to 30 written to every second row of the same table. The result must be that of separate arrays, and no other byte may change. One chosen call writes into its own structure until nothing changes. It never ends in SciPy today and ends with the small patch.
- **Outputs whose own elements share memory**, with one iteration at a time: images with the longest axis at any place and in any order in memory. The value that SciPy writes last must stay. Calls that repeat one iteration in Python until nothing changes must end after as many steps as today, or go on as today.
- **The C function itself on images and masks with stride 0** along one, some or all axes, with both its bytes and its answer whether anything changed. SciPy copies such images before it calls the function, except when it repeats one iteration in Python and reads the output of the caller again.
- **Arrays with stride 0**, made with `np.broadcast_to`, and arrays that cannot be written, as image, mask and structure.
- **Numbers of narrow types** as `origin`, `iterations`, `axes` and `border_value`, where sums with the sides of the structure may wrap.
- **Around both limits for the old loop**: all shapes with 61 to 67 elements in one, two and three dimensions, and images of two to ten axes that are all shorter than 8, or with one of 8 or 9. The same around 16, the length from which on an axis can become the one that the lines run along.
- **No memory**: an allocation in the C code that fails must raise a `MemoryError`, and the next call must be right.
- **Sizes that do not fit**: the C function itself gets arrays that claim up to 2^63 - 1 elements without having the memory. It must raise a `MemoryError`. An axis of length 1 may have any stride, also -2^63, which `x[:, ::2**60]` gives for `float64`, and 2^58 where SciPy is [wrong](#huge-strides).
- **Bits at every size**: most random calls have small images. So one more build packs all of them, and the loops for big-endian machines are forced by a macro in another one.

`--defects` plants 62 errors, one at a time, and each must be found by another answer, an exception or a crash. A call that only takes too long does not count. The same steps without an error must find nothing. It also runs the new test for SciPy on today's code, where it must fail or crash. `--sanitize` runs the patched C code under the address and undefined behavior sanitizers of GCC, which must report nothing, and must report three planted errors: a string of bits that is too short, a product of sizes that overflows before the test for it, and the absolute value of a stride of -2^63, which has none. NumPy allows that stride on an axis of length 1. All strings of bits of a call lie in one allocation, so they do not see a write from one string into the next. `--own` runs SciPy's own tests of `ndimage` on the patched code, those of the release and the patched `test_morphology.py` of main. `--tool` checks the reader of machine code that finds the [controls](../benchmarks/morphology-bits-plan.md) of the benchmark, with changes in small C files and the `llvm-objdump` of our Nix shell (`direnv exec .`). The unit test of that reader has one file in assembly and its recorded listing, since CI has no LLVM there, and `--tool` compares the listing with the real one. The benchmark driver compares every output again. These are samples, not a proof for all inputs.

**Not in these tests:** images of more than 2^31 elements. A planted error that cuts a position in the string to 32 bits is not found here. A reviewer ran three dilations of such images by hand, and they were right.

## Prior art

Packed binary images are an old idea. [Leptonica](http://www.leptonica.org/binary-morphology.html) and [MATLAB's `bwpack`](https://blogs.mathworks.com/steve/2008/12/19/packed-dilation-and-erosion/) use them, [RAPP](https://www.nongnu.org/rapp/doc/rapp/group__grp__binmorph.html) does so for structures up to 63 x 63 by our reading of its documentation, and
[Breuel](https://arxiv.org/abs/0712.0121) compares them with run lengths. We found no open pull request that makes these functions of SciPy faster. That does not show that there is none.

## Limits

- **No big-endian machine has run it.** Its loops were tested here only, by force.
- One machine (Zen 5), one compiler (GCC 14, SSE2) and one thread. Arm, MSVC and other caches are not measured.
- `iterations` of 2^31 is refused. Today that number just fits. And -2^31, which raises an `OverflowError` today and with the small patch alone, runs until nothing changes, as other numbers below 1 do.
- **On 32-bit machines** the patch refuses images of more than 2^28 elements, with the margin for the structure, for lack of memory. Some of them work today.
- **With more than one iteration results can differ if the elements of the output share memory with each other**, as only tricks like `as_strided` make. That holds for images of any shape, and `binary_propagation` and `binary_fill_holes` always have more than one. The value written last stays, so the result depends on the order of writing, and NumPy calls such writes unpredictable. With one iteration nothing changes: there such an output takes SciPy's loop. Nor does it where SciPy repeats one iteration in Python, as with `brute_force=True` or a structure whose center is false. The plan says [what we tried](../benchmarks/morphology-bits-plan.md#changes-after-a-review).
- **Some calls never end, today and with the patch.** If the center of the structure is false and the call runs until nothing changes, the image can change forever. In `scipy.ndimage.binary_dilation([1, 0], [1, 0, 1], iterations=-1)` the true element goes from one place to the other and back. `binary_propagation([1, 0], [1, 0, 1])` never ends either.
- **Unsigned NumPy integers as `origin` of a dilation** wrap today when SciPy changes their sign, as with `np.uint8(1)`, or with `np.uint8(0)` and an even side. Today's code then reads outside the image and can crash. With the patch they do what the same Python integer does, which is tested for a few.
- `binary_erosion` with one negative axis as a number, `axes=-1`, raises an error today, while `axes=(-1,)` works. The patches leave that alone.
- **Origins outside the structure** are not compared. SciPy reads past the end of the image for them today and can crash ([issue 22533](https://github.com/scipy/scipy/issues/22533)). The open [PR 26398](https://github.com/scipy/scipy/pull/26398) would refuse them. The patch would combine with it.
- The time saved does not reach a program that spends its time elsewhere.
