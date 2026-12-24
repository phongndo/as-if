# Images packed into bits in scipy.ndimage: plan

Written on 2026-12-23. **No official session has run.** The third version is the last one, [whatever comes out](#a-change-before-the-first-session). Exploratory screens on the same machine guided the plan and are not
evidence. [What they changed](#what-the-screens-changed) is at the end.

**Question.** [`bits.patch`](scipy_ndimage/bits.patch) packs the image of `binary_erosion` into one long string of bits. `binary_dilation`,
`binary_opening`, `binary_closing`, `binary_propagation`, `binary_fill_holes` and `binary_hit_or_miss` are built on it. They return the same bytes. Images of fewer than 64 elements keep the old loop for one
iteration. How much time does that save?

## Builds

| Arm | Meaning |
|---|---|
| `stock` | SciPy 1.18.1 as its wheel has it: the module `_nd_image` and `_morphology.py` |
| `again` | The C code of SciPy's main branch at `37167666` with [`documented.patch`](scipy_ndimage/documented.patch), built here with GCC 14 and the flags of SciPy's release build, and `_morphology.py` with the same patch |
| `pass` | The same with `bits.patch` on top |
| `pass-alt` | The same code as `pass`, with every function of `ni_morphology.c` 32 bytes further inside its cache line |

**Two patches.** In seven kinds of calls today's functions contradict their documentation, overwrite their own arguments, crash or give the wrong error. `documented.patch` repairs these, and the [study](../docs/morphology-bits.md#the-small-patch) lists them.
`bits.patch` is then compared with that code and changes no answer. So the time saved is not mixed with changed answers.

**Why SciPy's main branch.** It has two repairs of errors that 1.18.1 still has: writes outside the image when a structure is longer than the image ([PR 26674](https://github.com/scipy/scipy/pull/26674)), and outputs that NumPy had to copy
([PR 25646](https://github.com/scipy/scipy/pull/25646)). Both arms need them. `_morphology.py` is the same file in both.

[`morphology.sh`](scipy_ndimage/morphology.sh) ends with a stamp: SHA-256 of its sources, of the compiler's version, of the list of unchanged functions, of the places of all functions
of `ni_morphology.c` inside their cache lines, and of the four modules and three Python files. [`shift_half.py`](scipy_ndimage/shift_half.py) makes the second layout, and the build stops if a function is not at its place. The driver refuses to run if any of these files is missing or
differs. The reader ties every timed copy to the stamp.

Plain x86-64, as the wheels are. **Two baselines:** `again` says what the change does, and `stock` is what users have. Every ratio against either is published.

**Other libraries.** OpenCV's `erode`, scikit-image's `erosion` and `fill_voids` give the same result in 12 comparisons. These tell what a user can do today and where that stays faster. They decide nothing.

## Workloads

[`morphology_bits_cells.py`](morphology_bits_cells.py) lists the 157 comparisons. "Noise" is true for half of the elements at random. "Blobs" are smooth noise above 0.

- **Images and volumes**: 512 x 512, 2048 x 2048 and 128 x 128 x 128, with the default structure (a cross), the full 3 x 3 and a disk of radius 5, one and several iterations, opening, closing, propagation and filling holes.
- **Small images**, where only the fixed cost of a call counts: 1 x 1 to 64 x 64. The caller gives the structure in most of them, because the patch also saves the time to make the default structure, and that would hide a loss.
- **One axis**, `axes=-1`, on 8 x 8 and 512 x 512. The patch checks it once more in Python.
- **Long and thin**: 1 x 100,000, 2 x 100,000 and both transposed. The first version lost there.
- **Bad cases for the bits**: a background that is one long path across the rows, images whose lines are not next to each other in memory, and a structure as large as the image.
- **Other types**: `uint8`, `int16`, `int32`, `int64`, `float32` and `float64` as input, `float64` as output, an output that is the input, a mask.
- **New memory**: the patch needs half a byte more for each element in one erosion. In two comparisons every array comes from the operating system, page by page. In all others the program
  keeps the memory that it freed, as a program does that runs for long.
- **A program**: the distances between the surfaces of two volumes, as in measures of segmentations. Most of its time goes into a distance transform that the patch leaves alone.

All arms get the same input arrays. Their address modulo 4,096 is 16, 1,392 and 2,768 for the three seeds, and the record holds it. The arrays that a call makes itself lie where the allocator puts them.

## Protocol

[Paired blocks](README.md), 30 per comparison, both placements, three seeds, a fresh copy of every
module for each seed, byte equality of every output, sessions on CPU 11 and then CPU 14 at one
revision. One thread. The result of a block is freed before the next one begins.

A session runs in 29 [parts](parts.py) and would take about 14 minutes. That is an estimate from the last screen, as is that no part takes more than 45 seconds. Where the pairs of arms of a comparison would
take longer, they are spread over two or more parts. A pair always has its three seeds in one part. All limits hold for each part by itself. A part is repeated only if the driver rejects it for its
host, and the archive lists each such rejection.

## Decisions

A run is one comparison with one seed, placement and session, so a comparison has 12 runs. `again` has one placement, so `again` against `stock` has 6.

- **Primary**: six comparisons, each with its own limit. A gain counts if the 95% interval of every one of the 12 runs lies above the limit, against `again` and against `stock`. Each is judged
  alone.

| Comparison | Limit | Lowest run, second version | Lowest run, third version | Why this limit |
|---|---:|---:|---:|---|
| `dilation-full-64x64-noise` | 3 | 4.18 | 3.88 | The smallest gain of all primary comparisons. Below 3 the fixed cost of a call would weigh more than the work saved, and a patch of this size would not be worth it |
| `erosion-64x64-blobs` | 3 | 6.74 | 6.41 | The default call on a small image. The same limit, for the same reason |
| `erosion-512x512-blobs` | 8 | 14.98 | 15.13 | The most common call on an ordinary image. OpenCV shows that it can be 4 times faster still, so less than 8 would leave little reason for a patch |
| `erosion-disk5-512x512-blobs` | 20 | 56.78 | 72.59 | Runs should make a large structure nearly free. Below 20 this explanation would be in doubt |
| `fill-holes-512x512-blobs` | 10 | 18.16 | 17.74 | The call that programs wait for. `fill_voids` is a package made for it, and the limit is above its gain of about 8 in the screen |
| `fill-holes-128x128x128-blobs` | 6 | 12.19 | 11.95 | The same for a volume, as scans have it. More of its time goes into memory, so the limit is lower |

- **A loss** is a median ratio below 0.95. A comparison blocks if at least two of the six runs of one session
  lose, against `again` or against `stock`. One such run alone is listed as an accident. The [plan of LinRec](lin-rec-plan.md#what-changed-after-the-first-sessions)
  says why. Every loss is listed in the study.
- **Controls**: `distance_transform_cdt` on two images. The patch leaves them alone, and that is checked, not assumed. [`unchanged.py`](scipy_ndimage/unchanged.py) compares the machine code of
  each function of the module in `again` and `pass`, with everything that it can call. The driver notes which functions a call takes from the module. A call is a control only if
  all of them have equal code. A loss in a control is listed and does not block.
- Nothing is excluded after the runs. A different output byte in any run stops the session and refutes the claim.
- One machine and one thread. Nothing is claimed for other CPUs, other compilers or a SciPy built for AVX2.

## What the screens changed

In the order in which it happened, all before any official session. None of this is evidence, and none of these numbers may be quoted as a result.

1. **The rules came first**: 3 times at 64 x 64, 2 times for the disk on 512 x 512, 3 times for filling holes, and no comparison with two of six runs below 0.95. They did not move.
2. **The first version failed.** Four of eight comparisons at 64 x 64 were below 3 (the lowest 1.98). All 15 on 100,000 x 2 lost, down to 0.07, because a line had only two elements. At 16 x 16 with a structure from the
   caller it ran at 0.82 to 0.87 times the speed of the wheel.
3. **Its test had an error.** Two comparisons had the same name, and the table showed only the second. The raw files had both. Names must differ now, and a check says so.
4. **The second version** packs 64 bytes at a time by one transposition of a matrix of 8 x 8 bits, has one small loop for each type, lets lines run along an axis with at least 16 elements, and reflects the structure of a dilation in C.
   Its cost was counted in instructions before it was timed, on images other than those of the test.
5. **The second version passed** the same rules in six runs at six addresses of the data. The lowest median was 4.46 at 64 x 64, 36 for the disk, 12.9 for filling holes, and 1.03 among all 251 comparisons (8 x 8, the cross given by the caller).
   No run was below 0.95.
6. **Two changes after that.** Big-endian machines pack single bytes in a plain loop. The machine code of `ni_morphology.c` on this machine stayed the same. And `binary_dilation` checks `axes` before it calls the common function: a new test found that
   `axes=-1`, which works today, raised an error in the second version. This costs one comparison with `None` in all other calls. The test of point 5 was not repeated. Later screens cover it, at 8 x 8 and with `axes=-1`.
7. **Identical code differs too.** In the same kind of test the old code against a copy of itself gave single runs between 0.88 and 1.14, and 12 of 251 comparisons had two of six runs below 0.95. All 12 are images where the patch gains at least 4 times.
   Where it gains least, at 8 x 8, the copies stayed between 0.99 and 1.01.

## The screen behind the limits

Once with the driver of this plan and the second version, exploratory: 9 blocks a run, CPU 11, 12 runs for each comparison. The [limits](#decisions) were set after it and did not change since. The table has the lowest single run, against `again` or `stock`. The driver rejected one part for its host, and it ran again an hour later.
After the screen a structure as large as the image went from 40 x 40 to 24 x 24, because the old code needs 8 ms for one call at 40 x 40. Both gained more than 100 times there. The second version was not timed at the smaller size.

## A change before the first session

**The second version lost at 1 x 1.** With a structure from the caller it was 5% slower than `again` there. The medians were 0.949 (the cross) and 0.948 (the full 3 x 3), and 3 and 4 of 6 runs were below 0.95, so both comparisons would have blocked. Against the wheel it was 0.993 and 0.989.
The loss was about 110 ns in 2,060 ns, a fixed cost of the setup. The test of point 5 did not have these comparisons. No other comparison that uses the patched code had a run below 0.95.

**A probe failed.** `_center_is_true` calls `np.asarray` on a structure that is an array already. The rule was fixed before the probe ran: without this call, for both comparisons, all 12 runs against `again` at 0.95 or above and a median of at least 0.97.
It saved about 20 ns. The medians were 0.959 and 0.957, and one run was at 0.949. So that change was not made.

**The third version decides first.** One erosion of an image with fewer than 64 elements runs the old loop over single elements, before any setup for bits. The comparisons, the limits and the rule for losses did not move. Its terms were fixed before it was built:

1. 64 was chosen from instruction counts of the second version, by a rule written before the counts: the smallest power of two from which on it needs at most 0.95 times the instructions of `again`, for both structures, one erosion and one dilation, and all shapes of that many elements with up to three dimensions.
   At 32 elements the highest ratio was 0.964, at 64 it was 0.919, and it went on falling up to 512.
2. At 1 x 1, 2 x 2, 4 x 4 and just below 64 no call may need more than 1% more instructions than `again`. The highest of 1,521 ratios was 1.0063 (63 x 1 with a mask), and 1.0025 at 1 x 1, 2 x 2 and 4 x 4. The calls were 13 kinds, also with several iterations, with the default structure, the cross and the full one.
3. Then all tests again, with a build without this decision, since most random images are smaller, and all shapes of 61 to 67 elements.
4. Then the whole screen with new seeds (5, 23, 71) at new addresses. Once, exploratory, with 9 blocks a run on CPU 11: none of the 155 comparisons that use patched code had a run below 0.95, against `again` or against `stock`. The lowest run was 0.990, at 3 x 3 with a structure of the same size. At 1 x 1 with a structure from the caller the medians were 0.999 and 1.000.
   The two controls, which run identical machine code, had runs between 0.922 and 1.022. So single runs differ by that much without a cause in the code. The driver rejected five attempts at three parts because of other programs, and these parts ran again.
5. **No version follows this one**, whatever the screen or the sessions say.

**One repair after the tests and before that screen.** A dilation with a NumPy integer of a narrow or unsigned type as `origin` could raise an error: with `np.uint8(0)` the index of the center wrapped around. The second version had this error too, and the test had drawn only Python integers.
The index is now computed as today's code does it. The C code stayed the same. All tests and the counts of point 2 were repeated: no difference in any pair of builds, all 51 planted errors found, and 1.0028 as the highest of the 1,521 ratios.
