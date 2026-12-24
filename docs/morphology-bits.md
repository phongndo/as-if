# Images packed into bits in scipy.ndimage

[Patch](../benchmarks/scipy_ndimage/bits.patch) ·
[Small patch below it](../benchmarks/scipy_ndimage/documented.patch) ·
[Tests](../tests/morphology_bits.py) ·
[Plan](../benchmarks/morphology-bits-plan.md)

`binary_erosion` and `binary_dilation` of SciPy look at one element of the image after the other, and for each one at the elements around it. The results are only true or false. So the image can be
packed into bits, 64 elements in one word, and the same result comes from a few shifts and ANDs of whole words. The patch does this for any number of dimensions, any structure, masks and iterations.
It returns the same bytes in all [tests](#tests). Images of fewer than 64 elements keep the old loop for one iteration, because the setup for bits costs more than it saves there.

**Status: tested, no official session yet.** The [plan](../benchmarks/morphology-bits-plan.md) fixes the comparisons, the limits and what counts as a loss. The version before this one lost 5% on images of a single element, and the plan [says what changed](../benchmarks/morphology-bits-plan.md#a-change-before-the-first-session). The tables below are empty. They will show how many times faster the calls are on one thread: the range of all 24 runs, against the wheel and against SciPy's own C code built here.

<!-- images -->
| Image | Erosion | Erosion, full 3 x 3 | Erosion, disk of radius 5 | Filling holes |
|---|---:|---:|---:|---:|
| 16 x 16, noise | … | … | – | … |
| 64 x 64, blobs | … | … | – | … |
| 512 x 512, noise | … | – | … | … |
| 512 x 512, blobs | … | … | … | … |
| 2048 x 2048, blobs | … | – | – | … |
| 128 x 128 x 128, blobs | … | – | – | … |
<!-- end of images -->

**Where it gains least:**

<!-- least -->
| Image and call | Times faster |
|---|---:|
| 8 x 8, erosion, cross given by the caller | … |
| 1 x 1, erosion, cross given by the caller | … |
| 512 x 512, erosion, `x.T` in place of `x` | … |
| 100,000 x 2, erosion | … |
| 512 x 512, 5 erosions, blobs | … |
| 512 x 512, filling holes, one path across the rows | … |
| 2048 x 2048, erosion, all memory new | … |
| Distance between two surfaces in 64 x 64 x 64 | … |
<!-- end of least -->

- **Very small images** gain nothing: below 64 elements one iteration runs the old loop. A call costs a few microseconds in Python and for the setup, and that stays.
- **`x.T` in place of `x`** gains much less. The image then lies in memory by columns and the new result by rows. So the bits of one of the two are gathered or spread over many cache lines, one line for each element.
- **A program** gains what the binary functions take of it. The distance between two surfaces spends most of its time in `distance_transform_edt`, which stays as it is.

**Memory.** Peak of one call with its output, in bytes for each element of a `bool` image, as `tests/morphology_bits.py --memory` measures it:

| Call | Today | With the patch |
|---|---:|---:|
| One erosion, 4096 x 4096 | 1 | 1.5 |
| Filling holes, 4096 x 4096 | 4 | 2.5 |
| Filling holes, 256 x 256 x 256 | 4.2 | 2.5 |
| One erosion, 512 x 512, structure of 101 x 101 | 3,170 | 2.3 |

**One plain erosion needs half a byte more for each element.** Filling holes needs less. Large structures need far less: today SciPy makes a table with an entry for each element of the structure and each place near a border, which
[issue 17856](https://github.com/scipy/scipy/issues/17856) reports as "huge memory consumption".

## What a user can do today

OpenCV is faster for one erosion with a small structure, today and after this patch. For a `bool` image `x` of two dimensions this gives the same result:

```python
kernel = np.array([[0, 1, 0], [1, 1, 1], [0, 1, 0]], np.uint8)
y = cv2.erode(x.view(np.uint8), kernel, borderType=cv2.BORDER_CONSTANT, borderValue=0).view(bool)
```

Times in ns for each element, one thread:

<!-- elsewhere -->
| Image and call | Library | Its time | This patch |
|---|---:|---:|---:|
| 16 x 16, erosion | OpenCV 5.1.0 | … | … |
| 64 x 64, erosion | OpenCV 5.1.0 | … | … |
| 64 x 64, erosion | scikit-image 0.26.0 | … | … |
| 64 x 64, filling holes | fill_voids 2.1.2 | … | … |
| 512 x 512, erosion | OpenCV 5.1.0 | … | … |
| 512 x 512, erosion | scikit-image 0.26.0 | … | … |
| 512 x 512, erosion, disk of radius 5 | OpenCV 5.1.0 | … | … |
| 512 x 512, erosion, disk of radius 5 | scikit-image 0.26.0 | … | … |
| 512 x 512, 5 erosions | OpenCV 5.1.0 | … | … |
| 512 x 512, filling holes | fill_voids 2.1.2 | … | … |
| 2048 x 2048, erosion | OpenCV 5.1.0 | … | … |
| 128 x 128 x 128, filling holes | fill_voids 2.1.2 | … | … |
<!-- end of elsewhere -->

- OpenCV works on bytes with vector instructions and picks them for the CPU that it runs on. It has no masks, only two dimensions and no "until nothing changes". SciPy's wheel is for plain x86-64.
- `fill_voids` fills holes in two and three dimensions, with the default structure only.
- The binary functions of scikit-image call those of SciPy. It [deprecated them](https://github.com/scikit-image/scikit-image/pull/7665) in favour of its grey ones, which it found to be faster.

**Who calls these functions.** [nnU-Net](https://github.com/MIC-DKFZ/nnUNet) fills the holes in the mask of every scan. [MONAI](https://github.com/Project-MONAI/MONAI) erodes both segmentations for each surface distance and dilates until nothing changes to fill holes. nilearn erodes and
dilates brain masks. An open issue of 2021, [`binary_dilation` is very slow](https://github.com/scipy/scipy/issues/13991), asks for this.

## How it works

1. **One long string of bits.** Each axis gets a margin as wide as the structure reaches, filled with the value of the border. Then an element of the structure is one distance in the string, in any number of dimensions, and no
   border needs code of its own. The erosion is the AND of the string shifted by all distances. A dilation is the erosion of the inverted image with the reflected structure.
2. **Runs.** Elements of the structure that follow each other in the string form a run. The AND over a run of length n takes about log2(n) shifts, and all runs of the same length share them. The disk of radius 5 has 81 elements in 11 runs of 4 lengths.
3. **Iterations** look only at words that just changed, as SciPy does today with single elements. If the call runs until nothing changes, a change also runs through its whole word at once.
4. **Packing** turns 64 bytes into a word by one transposition of a matrix of 8 x 8 bits, and back. On big-endian machines a plain loop takes single bytes.

5. **Small images.** Below 64 elements one iteration runs SciPy's loop over single elements. 64 comes from [instruction counts](../benchmarks/morphology-bits-plan.md#a-change-before-the-first-session).

It is plain C without intrinsics. The patch adds 640 lines and removes 503: the lists of coordinates and the second function `binary_erosion2` are gone. The loop over single elements stays, so there are two ways to compute one erosion, and both need tests.

## The small patch

Seven kinds of calls change their answer, and only through `documented.patch`. `bits.patch` changes none on top of it. A reviewer can take or refuse its five hunks of code one by one. The last two are only about errors. A sixth hunk adds two tests to SciPy's `test_morphology.py`: one runs the crash below, one calls the functions with `axes=-1`.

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

## Tests

`tests/morphology_bits.py` keeps all arrays of a call in one buffer and compares the result, the error and every byte of that buffer:

- **Random calls** of all seven functions: 0 to 6 dimensions, 13 types and three that are refused, all orders of axes, steps, offsets and byte orders, structures of any shape up to 257 in a line and also as large as the image, origins, `axes` in any order, borders, masks,
  `brute_force`, 1 to 70 iterations and until nothing changes, and outputs that are the input, the mask or the structure, or overlap them.
- **A slow reference** in Python, written from SciPy's documentation, for the small calls.
- **Lines** of 65 to 130 elements as structures, with a single false element at every place. Random calls alone missed one planted error there.
- **Axes**: every order of one, two or three axes of a volume, positive, negative and mixed, with all sides up to 3 and all origins (for three axes only the lowest and the highest). All seven functions run, some of them also with 2 iterations or until nothing changes, and must
  give what they give for the same call written out for all axes. The first generator of random calls drew only axes from 0 up, in ascending order. That hid two errors: with one negative axis, which works today, a dilation of an earlier version of this patch raised an error, and today's code has the
  crash of hunk 3.
- **Wrong and unusual arguments**, one at a time. A call with two wrong arguments may name the other one, because a dilation now makes its checks in the order of an erosion.
- **SciPy itself**: main without any patch and the wheel, for all calls that `documented.patch` leaves alone. For the wheel also without the calls that main has repaired.
- **Shared memory**: input, output, mask and structure as views of one small buffer, each with its own strides, gaps, signs and order of axes, so that they meet in part. Also chosen cases, such as rows 14 to 30 written to every second row of the same table. The result must be that of separate arrays, and no other byte may change.
- **Numbers of narrow types** as `origin`, `iterations`, `axes` and `border_value`, where sums with the sides of the structure may wrap.
- **Around 64 elements**: all shapes with 61 to 67 elements in one, two and three dimensions.
- **Bits at every size**: most random calls have small images. So one more build packs all of them, and the loops for big-endian machines are forced by a macro in another one.

`--defects` plants 51 errors, one at a time, and each must be found. The same steps without an error must find nothing. It also runs the new test for SciPy on today's code, where it must fail or crash. `--own` runs SciPy's own tests of `ndimage` on the patched code, those of the release and the patched `test_morphology.py` of main. The benchmark driver compares every output again. These are samples, not a proof for all inputs.

## Prior art

Packed binary images are an old idea. [Leptonica](http://www.leptonica.org/binary-morphology.html) and [MATLAB's `bwpack`](https://blogs.mathworks.com/steve/2008/12/19/packed-dilation-and-erosion/) use them, [RAPP](https://www.nongnu.org/rapp/doc/rapp/group__grp__binmorph.html) does so for structures up to 63 x 63, and
[Breuel](https://arxiv.org/abs/0712.0121) compares them with run lengths. We found no open pull request that makes these functions of SciPy faster. That does not show that there is none.

## Limits

- **No big-endian machine has run it.** Its loops were tested here only, by force.
- One machine (Zen 5), one compiler (GCC 14, SSE2) and one thread. Arm, MSVC and other caches are not measured.
- `iterations` of 2^31 is refused. Today that number just fits.
- **An output that overlaps itself**, made with `as_strided`, is not compared. Several elements of the result then share one place, and which one stays depends on the order of writing. NumPy calls such writes unpredictable.
- **Unsigned NumPy integers as `origin` of a dilation** wrap today when SciPy changes their sign, as with `np.uint8(1)`, or with `np.uint8(0)` and an even side. Today's code then reads outside the image and can crash. With the patch they do what the same Python integer does, which is tested for a few.
- `binary_erosion` with one negative axis as a number, `axes=-1`, raises an error today, while `axes=(-1,)` works. The patches leave that alone.
- **Origins outside the structure** are not compared. SciPy reads past the end of the image for them today and can crash ([issue 22533](https://github.com/scipy/scipy/issues/22533)). The open [PR 26398](https://github.com/scipy/scipy/pull/26398) would refuse them. The patch would combine with it.
- The time saved does not reach a program that spends its time elsewhere.
