# Images packed into bits in scipy.ndimage: plan

Written on 2026-12-23. **No official session has run.** The code is the third version with [a few changes after a review](#changes-after-a-review), and it is the last one, whatever comes out. Exploratory screens on the same machine guided the plan and are not
evidence. [What they changed](#what-the-screens-changed) is at the end.

**Question.** [`bits.patch`](scipy_ndimage/bits.patch) packs the image of `binary_erosion` into one long string of bits. `binary_dilation`,
`binary_opening`, `binary_closing`, `binary_propagation`, `binary_fill_holes` and `binary_hit_or_miss` are built on it. They return the same bytes. Images of fewer than 64 elements, and those whose axes are all shorter than 8, keep the old loop for one
iteration. How much time does that save?

## Builds

| Arm | Meaning |
|---|---|
| `stock` | SciPy 1.18.1 as its wheel has it: the module `_nd_image` and `_morphology.py` |
| `again` | SciPy's main branch at `37167666` **with** [`documented.patch`](scipy_ndimage/documented.patch), so not SciPy's own code: the C code built here with GCC 14 and the flags of SciPy's release build, without the options that Nix's compiler adds by itself, and `_morphology.py` with the same patch |
| `pass` | The same with `bits.patch` on top |
| `pass-alt` | The same C code as `pass`, with every function of `ni_morphology.c` 32 bytes further inside its cache line. The compiler then fills the gaps between some loops with other padding |

**Two patches.** In seven kinds of calls today's functions contradict their documentation, overwrite their own arguments, crash or give the wrong error. `documented.patch` repairs these, and the [study](../docs/morphology-bits.md#the-small-patch) lists them.
`bits.patch` is then compared with that code. It changes an answer only for [strides whose products do not fit into 64 bits](../docs/morphology-bits.md#huge-strides), where SciPy's is wrong, and with more than one iteration for [outputs whose own elements share memory](../docs/morphology-bits.md#limits). No comparison here has either. So the time saved is not mixed with changed answers.

**Why SciPy's main branch.** It has two repairs of errors that 1.18.1 still has: writes outside the image when a structure is longer than the image ([PR 26674](https://github.com/scipy/scipy/pull/26674)), and outputs that NumPy had to copy
([PR 25646](https://github.com/scipy/scipy/pull/25646)). Both arms need them. `_morphology.py` is the same file in both.

[`morphology.sh`](scipy_ndimage/morphology.sh) ends with a stamp: SHA-256 of its sources, of the compiler's version, of the list of unchanged functions, of the places of all functions
of `ni_morphology.c` inside their cache lines, and of the four modules and three Python files. [`shift_half.py`](scipy_ndimage/shift_half.py) makes the second layout, and the build stops if a function is not at its place, or if the function of the controls is not in that list. The driver refuses to run if any of these files is missing or
differs. The reader ties every timed copy to the stamp.

Plain x86-64, as the wheels are. **Two baselines:** `again` says what `bits.patch` does, and `stock` is what users have. Both are timed in every comparison, and **every run is judged against the faster one of the two**, with the same seed, placement and session. The study quotes that gain. The reader also prints `stock` against `again` for each comparison, and says in how many `again` is slower:
those where at least two of the three runs of a session are below 0.95.

**Other libraries.** OpenCV's `erode`, scikit-image's `erosion` and `fill_voids` give the same result in 12 comparisons. These tell what a user can do today and where that stays faster. They decide nothing.

## Workloads

[`morphology_bits_cells.py`](morphology_bits_cells.py) lists the 176 comparisons. "Noise" is true for half of the elements at random. "Blobs" are smooth noise above 0.

- **Images and volumes**: 512 x 512, 2048 x 2048 and 128 x 128 x 128, with the default structure (a cross), the full 3 x 3 and a disk of radius 5, one and several iterations, opening, closing, propagation and filling holes.
- **Small images**, where only the fixed cost of a call counts: 1 x 1 to 64 x 64. The caller gives the structure in most of them, because the patch also saves the time to make the default structure, and that would hide a loss.
- **One axis**, `axes=-1`, on 8 x 8 and 512 x 512. The patch checks it once more in Python.
- **Many short axes**: five of 4 and ten of 2 elements, with three elements along the last axis as structure and an image that is all false, where the old loop is fastest. One iteration, and for the ten axes also two.
- **Small volumes** of 8 x 8 x 7 and 9 x 9 x 9 that are all false, with the default structure and with three elements along one axis, and a dilation of 8 x 8 x 7 that is all true. An erosion loses most on images that are all false and a dilation on those that are all true, so 8 x 8 and 8 x 8 x 7, the smallest images here that take the new loop, have both.
- **An output given by the caller** at 1 x 1, where the check for shared memory counts most.
- **A tall structure**, 21 x 1, on steep stripes: 3 and 10 iterations, and until nothing changes.
- **Long and thin**: 1 x 100,000, 2 x 100,000 and both transposed. The first version lost there.
- **Bad cases for the bits**: a background that is one long path across the rows, images whose lines are not next to each other in memory, and a structure as large as the image.
- **Other types**: `uint8`, `int16`, `int32`, `int64`, `float32` and `float64` as input, `float64` as output, an output that is the input, a mask.
- **New memory**: the patch needs half a byte more for each element in one erosion. In two comparisons every array comes from the operating system, page by page. In all others the program
  keeps the memory that it freed, as a program does that runs for long.
- **A program**: the distances between the surfaces of two volumes, as in measures of segmentations. A large part of its time goes into a distance transform that the patch leaves alone.

**Many inputs in turn.** Every comparison goes through as many inputs as make 64 MiB together, twice the last cache, rounded up to a power of two and at most 256. The fewest are 16, at 2,048 x 2,048. Only `dilation-full-one-64x64-noise` repeats a single input, on purpose: it shows what a reader sees who times one image in a loop. A program filters one image after another, and a single small
image teaches the branch predictor the old code. All arms take the same arrays in the same order. In a pair the second arm is half a round ahead, because it would otherwise find each input in the cache that the first arm has just read. The next pair goes on where the last one stopped.

- Images with blobs are independent up to 4 Mi elements together, so 16 images of 512 x 512 and one of 2,048 x 2,048. The others are these, shifted around their edges by random amounts.
- Images that are all true or all false, the path and the stripes have no random part. There the inputs differ only in their place in memory. At 1 x 1 and 3 x 3 many are equal.
- The address of the first input modulo 4,096 is 16, 1,392 and 2,768 for the three seeds, and each further one lies 1,040 bytes further on. The record holds the first address and the number of inputs. The arrays that a call makes itself lie where the allocator puts them.
- Before the clock runs, every result of every arm is compared with that of the wheel. Where another library gives another result, the pair with that library leaves this input out and the record names it. If more than a quarter of the inputs differ, the driver stops. Our own arms have no such exception. In the timed blocks it is the last one of each block.

## Protocol

[Paired blocks](README.md), 30 per comparison, both placements, three seeds, a fresh copy of every
module for each seed, byte equality as described above, sessions on CPU 11 and then CPU 14 at one
revision. One thread. The result of a block is freed before the next one begins.

A session runs in 32 [parts](parts.py) and would take about 15 minutes. That is an estimate from the last screen, as is that no part takes more than 45 seconds. Where the pairs of arms of a comparison would
take longer, they are spread over two or more parts. A pair always has its three seeds in one part. All limits hold for each part by itself. A part is repeated only if the driver rejects it for its
host, and the archive lists each such rejection. No part of the second session may begin before the first session has ended, and the reader refuses records where one did.

## Decisions

A run is one comparison with one seed, placement and session, so a comparison has 12 runs. `again` has one placement, so `again` against `stock` has 6.

- **Primary**: six comparisons, each with its own limit. A gain counts if the 95% interval of every one of the 12 runs lies above the limit, against `again` and against `stock`, and so against the faster one. Each is judged
  alone.

| Comparison | Limit | Lowest run, second version | Lowest run, third version | Why this limit |
|---|---:|---:|---:|---|
| `dilation-full-64x64-noise` | 3 | 4.18 | 3.88 | The smallest gain of all primary comparisons. Below 3 the fixed cost of a call would weigh more than the work saved, and a patch of this size would not be worth it |
| `erosion-64x64-blobs` | 3 | 6.74 | 6.41 | The default call on a small image. The same limit, for the same reason |
| `erosion-512x512-blobs` | 8 | 14.98 | 15.13 | The most common call on an ordinary image. OpenCV is faster still, so less than 8 would leave little reason for a patch |
| `erosion-disk5-512x512-blobs` | 20 | 56.78 | 72.59 | Runs should make a large structure nearly free. Below 20 this explanation would be in doubt |
| `fill-holes-512x512-blobs` | 10 | 18.16 | 17.74 | The call that programs wait for. `fill_voids` is a package made for it, and the limit is above its gain in the screen |
| `fill-holes-128x128x128-blobs` | 6 | 12.19 | 11.95 | The same for a volume, as scans have it. More of its time goes into memory, so the limit is lower |

- **If a primary comparison misses its limit.** This was fixed on 2026-12-24, after the decision for [many inputs in turn](#workloads) and before any time with them, because the limits come from runs with one input. No limit moves, and no other comparison takes the place of one that misses.
  It misses if the 95% interval of any of its runs does not lie above the limit, against `again` or against `stock`. If that happens in the exploratory run of these six before the sessions, it is no primary comparison any more: its row stays in the table, marked as missed, with the number.
  If it happens in a session, the study names it as missed, gives the measured range and claims no more. The reader writes that sentence. The other primary comparisons stay as they are, and the rule for losses holds for it as for all.
- **A loss** is a median ratio below 0.95 against the faster baseline. A comparison blocks if at least two of the six runs of one session
  lose. One such run alone is listed as an accident. The [plan of LinRec](lin-rec-plan.md#what-changed-after-the-first-sessions)
  says why. Every loss is listed in the study.
- **Nine expected losses**, named here before any session. Each blocks only if two of the six runs of a session are below its own lower limit. All numbers for them are exploratory, and the study lists what the sessions give.

  | Comparison | Lower limit | Seen before | Cause |
  |---|---:|---|---|
  | `erosion-tall-512x512-stripes`: structure of 21 x 1 on steep stripes until nothing changes | 0.70 | 0.78 times the speed of the wheel in one run of a review | Each round moves the edges by a few elements, but works on whole words. The structure has no two elements side by side in a line, so each word that changed costs 21 steps. The old code does them for single elements and stops at the first false one. With 3 and 10 iterations the ordinary rule holds |
  | `erosion-cross-into-1x1-noise`: 1 x 1 with an output given | 0.90 | 1.04 times the instructions of the wheel, 1.03 times those of SciPy's main branch | `documented.patch` checks the structure for shared memory, which is one more call into NumPy |
  | `erosion-last-axis-2-2x2x2x2x2x2x2x2x2x2-false`: ten axes of 2, two iterations | 0.50, **a guess from instruction counts**, not from a time | 1.68 times the instructions of the faster baseline. Later 0.557 in the search with the final module | Lines of two elements. For several iterations there is no old loop left to fall back to |
  | `erosion-last-axis-until-2x2x2x2x2x2x2x2x2x2x2x2-false`: twelve axes of 2, until nothing changes | 0.25 | 0.338 in the [search](#changes-after-a-review), 0.336 with the final module | The same, with more axes |
  | `erosion-last-axis-until-3x3x3x3x3x3x3-false`: seven axes of 3, until nothing changes | 0.45 | 0.531 in the search, 0.529 with the final module | The same with lines of three elements |
  | `erosion-last-axis-8x4x4x4x4-false` | 0.70 | 0.793 in the search, 0.779 with the final module | One iteration just above the limit for the old loop. The image is all false, so the old loop stops at the first neighbor, and the bits are set up for nothing |
  | `erosion-last-axis-9x9x9x9-false` | 0.75 | 0.841 in the search, 0.835 with the final module | The same |
  | `erosion-1x1x3-8x8x7-false` | 0.80 | 0.872 in a [screen](#changes-after-a-review), 0.865 with the final module | The same in a small volume. It costs less than a microsecond a call |
  | `erosion-3x1x1-9x9x9-false` | 0.80 | 0.907 in the same screen, 0.919 with the final module | The same |
- **Controls**: `distance_transform_cdt` on two images. The patch leaves them alone, and that is checked, not assumed. [`unchanged_addresses.py`](scipy_ndimage/unchanged_addresses.py) compares the machine code of
  each function of the module in `again` and `pass`, with everything that it can call. It replaces the reading of the code in [`unchanged.py`](scipy_ndimage/unchanged.py), which the sessions of another study pin: that tool lost a method whose helper
  had only moved, and missed changes behind addresses, short jumps, constants of some instructions, and variables of other files. The new one takes every instruction from a disassembler and calls a function changed if it does not understand it. The driver notes which functions a call takes from the module, and compares the controls with this plan before it takes the first time.
  A call is a control only if all of its functions have equal code. A loss in a control is listed and does not block. That holds against `again`: in `pass` the machine code is the same, and in `pass-alt` one function of the controls, `distance_transform_op`, differs in the padding between its loops. The wheel is another build, so against `stock` the reader does not call it a control.
  A loss against the wheel blocks, as everywhere.
- **A loss against the wheel blocks**, also if `again` is slower than the wheel there too.
- Nothing is excluded after the runs. A different output byte in any run stops the session and refutes the claim.
- One machine and one thread. Nothing is claimed for other CPUs, other compilers or a SciPy built for AVX2.

## What the screens changed

In the order in which it happened, all before any official session. The numbers of these screens and counts are not in this repository, so they are not quoted.

1. **The rules came first**: 3 times at 64 x 64, 2 times for the disk on 512 x 512, 3 times for filling holes, and no comparison with two of six runs below 0.95. They did not move.
2. **The first version failed.** It missed the limit in some comparisons at 64 x 64, lost on images of 100,000 x 2, because a line had only two elements, and was slower than the wheel at 16 x 16 with a structure from the caller.
3. **Its test had an error.** Two comparisons had the same name, and the table showed only the second. The raw files had both. Names must differ now, and a check says so.
4. **The second version** packs 64 bytes at a time by one transposition of a matrix of 8 x 8 bits, has one small loop for each type, lets lines run along an axis with at least 16 elements, and reflects the structure of a dilation in C.
   Its cost was counted in instructions before it was timed, on images other than those of the test.
5. **The second version passed** the same rules at six addresses of the data, without a run below 0.95.
6. **Two changes after that.** Big-endian machines pack single bytes in a plain loop. The machine code of `ni_morphology.c` on this machine stayed the same. And `binary_dilation` checks `axes` before it calls the common function: a new test found that
   `axes=-1`, which works today, raised an error in the second version. This costs one comparison with `None` in all other calls. The test of point 5 was not repeated. Later screens cover it, at 8 x 8 and with `axes=-1`.
7. **Identical code differs too.** In the same kind of test the old code against a copy of itself had comparisons with two of six runs below 0.95, all of them on images where the patch gains several times. At 8 x 8, where it gains least, the copies stayed close together.

## The screen behind the limits

Once with the driver of this plan and the second version, exploratory: 9 blocks a run, CPU 11, 12 runs for each comparison. The [limits](#decisions) were set after it and did not change since. The table has the lowest single run, against `again` or `stock`. **These numbers are exploratory. They only show how far above the limits the screens were, their raw files are not in this repository, and no other page may quote them.** The driver rejected one part for its host, and it ran again an hour later.
After the screen a structure as large as the image went from 40 x 40 to 24 x 24, because the old code needs long for one call at 40 x 40. The second version was not timed at the smaller size.

## A change before the first session

**The second version lost at 1 x 1.** With a structure from the caller it was slower than `again` there by more than the rule for losses allows, for the cross and for the full 3 x 3. The loss was a fixed cost of the setup. The test of point 5 did not have these comparisons.
No other comparison that uses the patched code had a run below 0.95.

**A probe failed.** `_center_is_true` calls `np.asarray` on a structure that is an array already. The rule was fixed before the probe ran: without this call, for both comparisons, all 12 runs against `again` at 0.95 or above and a median of at least 0.97. The probe missed it, so that change was not made.

**The third version decides first.** One erosion of an image with fewer than 64 elements runs the old loop over single elements, before any setup for bits. The comparisons, the limits and the rule for losses did not move. Its terms were fixed before it was built:

1. The limit of 64 elements was chosen from instruction counts of the second version, by a rule written before the counts: the smallest power of two from which on it needs at most 0.95 times the instructions of `again`, for both structures, one erosion and one dilation, and all shapes of that many elements with up to three dimensions.
2. At 1 x 1, 2 x 2, 4 x 4 and just below 64 no call may need more than 1% more instructions than `again`, with one and with several iterations. It was met.
3. Then all tests again, with a build without this decision, since most random images are smaller, and all shapes of 61 to 67 elements.
4. Then the whole screen with new seeds (5, 23, 71) at new addresses, exploratory. No comparison that uses patched code had a run below 0.95. The two controls did. Against `again`, with identical machine code, their runs were between 0.930 and 1.022, and `chamfer-64x64-noise` had two of six below 0.95.
   **So the rule for blocking would have fired there on unchanged code.** The rule stays. The lowest run against the wheel, which is another build, was 0.922. The [table of limits](#decisions) has the lowest runs of the primary comparisons.
5. **No version follows this one**, whatever the sessions say. A [review](#changes-after-a-review) before the sessions led to more changes of the C code all the same: a second limit for the old loop, the old loop for arrays that share memory with themselves, and five places that could overflow.

**One repair after the tests and before that screen.** A dilation with a NumPy integer of a narrow or unsigned type as `origin` could raise an error: with `np.uint8(0)` the index of the center wrapped around. The second version had this error too, and the test had drawn only Python integers.
The index is now computed as today's code does it. The C code stayed the same. All tests and the counts of point 2 were repeated, with the same outcome.

## Changes after a review

**All on 2026-12-24 and before the first session.** The 157 comparisons of the version before, their limits and the number 0.95 stayed the same. A review of the committed package found no wrong byte, and what follows.

- In the last screen `again` was slower than the wheel in many comparisons. So every run is now judged against the faster one of the two, and the reader counts these comparisons. Part of it came from the way we built, see the next point. The rest came from SciPy's main branch and, in calls with a mask, from `documented.patch`.
- **All modules are built again without the options that Nix's compiler adds by itself**: a stack protector, probes of the stack, `_FORTIFY_SOURCE`, `-fno-strict-overflow`, frame pointers and registers cleared before each return. SciPy's wheel has no stack protector, and all our modules had one, `again` and `pass` alike. `morphology.sh` now turns these options off.
  Our modules were also linked in another way: they exported 37 to 43 functions and called their own functions through a table, while the wheel exports only `PyInit__nd_image`. They now take the version script and the hidden symbols of SciPy's own build. The script checks each finished module for all of this and stops if one differs from the wheel there.
  With `-fno-strict-overflow` GCC's sanitizer does not report signed overflow either. It now runs without that option, and has to report a planted one.
  All screens in this plan, and the runs behind the limits and the marks, are from the builds with these options.
- **The C code changed in two places**: here, and for outputs whose elements share memory, below. A review found that images of many short axes were slower than today, in its exploratory run down to a third of the speed with twelve axes of 2. One iteration now runs the old loop if all axes are shorter than 8, an eighth of the limit for small images.
  **The rule for this number was changed once, after the counts and before any time on this build.** The first rule was the smallest power of two from which on no image in our counts needs more instructions than with the faster baseline. It gave 16. It did not weigh what other images give up, and that is up to a factor of 2.5 in the second table, and more on images that are all true.
  The rule is now: **the smallest power of two at which no image in our counts needs more than 1.02 times the instructions of the faster baseline.** It gives 8, and 4 fails it. A loss begins at 5%.
  Both tables are exploratory counts of user instructions, as parts of those of the faster baseline. No other page may quote them. The first has the highest number of all images with that longest axis, one erosion with ones(3) along the last axis or with the cross:

  | Longest axis | 2 | 4 | 7 | 8 | 9 | 16 |
  |---|---:|---:|---:|---:|---:|---:|
  | Always bits | 2.765 | 1.728 | 1.122 | 1.015 | 1.002 | 0.981 |

  The 1.015 is an image with one axis of 8 and eleven of 2. Nine more images of this kind, with one axis of 8 or 9, were above 1.00. Dilations are not part of the rule. The highest that we counted there, with one axis of 8 or 9 and all others of 2, was 1.019. The second table has one iteration on noise with a structure of ones, 3 along each axis:

  | Image | 8 x 8 | 15 x 15 | 8 x 8 x 8 | 15 x 15 x 15 |
  |---|---:|---:|---:|---:|
  | Erosion with bits | 0.87 | 0.76 | 0.49 | 0.39 |
  | Erosion with the old loop | 1.00 | 0.99 | 0.99 | 0.97 |
  | Dilation with bits | 0.62 | 0.58 | 0.44 | 0.38 |
  | Dilation with the old loop | 0.69 | 0.72 | 0.83 | 0.89 |
  This replaces the sentence that no version follows the third. The reason is a loss that was found before any session, and the limits of the primary comparisons did not move.
- **Four places in the C code could overflow**, all where the string of bits is laid out, and none with a wrong result that we know of. A product was computed before the test that it fits, the test itself could overflow, the stride of an axis of length 1 was negated, and on machines with 32 bits the memory for the runs could be asked for with a size of 0. The review found the first, reading the code again the others. The last one is by reading only.
  A fifth came with the check for shared memory, which took the absolute value of each stride. An axis of length 1 may have the stride -2^63, and that has none. No result was wrong. The sanitizers found it, and they now have to report it as a planted error.
- **`documented.patch` was slower with an output given at 1 x 1**, because it checks the structure for shared memory too. One attempt to repair it, five lines of Python without a call for the type of the output and without a generator, took away most of the difference but missed its aim of 2% more instructions than the main branch. So it is one of the expected losses.
- Seven comparisons are new: three with many short axes, one with an output at 1 x 1, and three with the tall structure. Three of them are [expected losses](#decisions). Twelve more came later: `dilation-full-one-64x64-noise`, four from the search over many short axes, five with small volumes and two dilations at 8 x 8, all before any session. That makes 176.
- **Every comparison now takes many inputs in turn**, see [Workloads](#workloads). Until then it repeated one. The reason was the control `chamfer-64x64-noise`: in an exploratory screen on this build, `again` against `pass` had a median of 0.94 there, although both run the same machine code, and so had the
  wheel against `pass`. So the arm that came second in a pair lost, whichever it was. In a test with two copies of one module the second one had about 100 more mispredicted branches in a call, of 1,100, in 7 of 8 cases, and was slower by 1 to 5% in 7 of 8. Three other comparisons did not show it. The branch predictor had learned
  the 4,096 random elements for the first arm. That test shows the direction, not the whole loss.
- **The primary comparisons with inputs in turn** were timed once before the sessions, exploratory, on images of other seeds. The lowest runs against the faster baseline were 10.07, 7.47, 14.9, 59.2, 17.7 and 12.4, in the order of the [table of limits](#decisions). So none missed its limit, and no limit moves.
  The first two have three seeds, the next three two and the last one a single seed, because the run stopped at the difference of the next point. The first one had 3.88 with one repeated image: the time of the patch stayed the same, that of the old code went from 3.5 to 9.1 ns for each element. The study gives both numbers, and `dilation-full-one-64x64-noise` is a comparison for it.
- **`fill_voids` differs.** For some of these volumes it gives another result than the wheel. So we labelled the background of each input and compared all three with the elements that no path connects to the border. In 192 volumes of 128^3, 32 for each of the six seeds, SciPy and the patch were always right.
  `fill_voids` 2.1.2 with its default options filled too much in 17 of them, 2 to 52 elements that are open to the border, and in no more than 5 of the 32 volumes of a seed. In 1,536 images each of 64 x 64 and 512 x 512 all three were right. This was exploratory. The study has [the smallest case](../docs/morphology-bits.md#what-a-user-can-do-today) that we cut out of one volume.
- **No loss is excused by the build any more.** An earlier version of this plan let a loss of the controls and of two comparisons with many short axes pass against the wheel if `again` was slower than the wheel too. With the options of SciPy's build and without the effect of the order nothing was left to excuse: in that
  screen `again` was within 2% of the wheel in all four, if the pairs are compared in which both come first. This was decided after these exploratory times and before any session. It makes the rule stricter.
- Several iterations over many short axes can be slower than today, and nothing repairs that: the patch removed the old code for them.
- **We looked at this limit once more and left it at 8.** The counts had no small volumes. So we timed them, with this rule: raise the limit to the smallest number from which on no image of two or three dimensions is below 0.95 with bits. All of this is exploratory, one iteration, two rounds, against the faster baseline.
  In the first screen 18 calls were below 0.95, and the rule gave 10. But 10 x 10 x 10 was at 0.951 there, so a second screen took more shapes of 10 to 13 elements. In both together 59 of 4,392 calls were below, and the rule gave 16. All 59 are erosions of an image that is all false, with one element or three along one axis. The lowest had 0.865, each lost 0.15 to 0.49 microseconds, and no longest axis was above 12.
  **The rule was wrong, so we dropped it.** It took for granted that the old loop costs nothing against the baselines, which run the same C code. In two builds that take the old loop there, 109 and 135 of the 3,276 calls with a longest axis of 8 to 15 were below 0.95 with the old loop too, down to 0.735. That loop took 0.62 to 1.50 times as long in one of these builds as in the other.
  So a limit of 16 would have more and larger losses, others in each build, and would give up a gain of more than 1.3 in 2,566 of these calls. With 8 nothing is chosen after the data: this plan had it before. Two of these calls are now [expected losses](#decisions), and the default structure on the same two volumes is judged by the ordinary rule. With several iterations none of 1,040 calls was below 0.95.
  These numbers are of the module before the last change in C, which added the check for [elements that share memory](#changes-after-a-review). **With the final module the same 4,392 calls lost a little more**: 98 were below 0.95, 91 of them in three dimensions, the lowest at 0.854 (8 x 8 x 7, one element). Each lost 0.11 to 0.53 microseconds, and the longest axis went up to 13.
  All 98 are again erosions of an all-false image with one element or three along one axis, and with several iterations again none of 1,040 was below 0.95. The two modules were timed at different times, so we cannot say how much of this comes from the new check. The limit of 8 and the two lower limits of 0.80 stay as they were.
- **Strides whose products do not fit into 64 bits.** In 99,792 calls of the review with such strides the wheel was wrong in 872. The patch was right in 714 of these and gave the wheel's wrong bytes in the other 158, which all ran SciPy's loop. Of the 72,864 calls that ran the new one none was wrong. So `bits.patch` does change answers, but only wrong ones. These counts are the reviewer's and are not in this repository. `tests/morphology_bits.py` has [one such call](../docs/morphology-bits.md#huge-strides).
- **Outputs whose own elements share memory**, as `as_strided` makes them, gave other results with `bits.patch`, because the value written last stays and the new loop writes line after line along an axis that depends on the image. **Our first test did not show it for one iteration.** Every image there had its longest axis last and lay in memory in C order,
  and then the new loop writes in the same order as SciPy's. A reviewer found a call with one iteration, an image of 32 x 2, that differs. So the C code changed: with one iteration such an output now takes SciPy's loop, and so does an image of this kind. The check looks only at shapes and strides. With more than one iteration it stays as it is, because NumPy calls such writes unpredictable.
  The test now has images with the long axis at any place and in other orders in memory. In an exploratory run of 138,830 calls between closed pages of memory, 117,005 of them with an input, a mask or an output of this kind, no module read or wrote outside of its arrays, and every call ended within 5 seconds.
  Of 16,928 calls with one iteration and such an output, the code before this change differed from `again` in 2,529 and the code with it in none. With more than one iteration it differs in 18,676 calls, all with such an output. With only an input or a mask of this kind none differed.
  That run left out calls that go on until nothing changes with a structure whose center is false: SciPy repeats these in Python, and some [never end](../docs/morphology-bits.md#limits), also in its main branch. There the next step reads the output of the step before, and that is why the check looks at the image too. **We missed this at first as well.** In one call with an output of 200 x 3 and strides of 0, `again` never ended and the patch did. The trace showed why: SciPy marks a neighbor outside of the image
  by the number `max_size * max_stride + 1`. If all strides are 0 this is 1, so each neighbor with a coordinate of 1 counts as outside. The new loop reads such an image correctly, and so gave other bytes in the second step. The patch now keeps SciPy's error there. No ordinary call meets it, because SciPy copies an image that is not contiguous before it calls the C code. In 4,000 direct calls of the C function, 1,530 of them with a stride of 0 in the image, the code before this change differed from `again` in 27 and the code with it in none.
  We then ran the calls that the first run left out, also exploratory: 42,322 calls that repeat one iteration in Python until nothing changes, 35,658 of them with an input, a mask or an output of this kind. SciPy's main branch, `again` and the final module agreed in all of them. The same 406 calls did not end within 0.4 seconds in each of the three, and the others gave the same bytes.
  The code before this change went the other way in 75 calls: 45 that end in `again` did not end with it, and 30 the reverse. A call that did not end in 0.4 seconds may still end later, so that number says nothing about calls that never end.
- The tests got masks with stride 0, arrays that cannot be written, a failed allocation, images of many short axes, six more planted errors, a call that never ends today, and a run under sanitizers. A planted error that is only noticed because a call takes too long no longer counts as found.
- The study says which part of the gain comes from the kept structure and not from bits, lists the eight lowest gains of the record next to the chosen cases, and lists every loss. The reader refuses a study without them, and other versions of the libraries than the study names.
- **Four comparisons with short axes are new, because the review found losses there that no comparison showed.** Its exploratory run of 553 calls had 24 below 0.95 times the speed of the faster baseline, down to 0.49 at twelve axes of 2. Nobody has reported a program with such arrays to us, but the study must show the loss.
  This rule was fixed before the run that chooses the images and limits. That run times erosions and dilations with three elements along the first or the last axis on images that are all false, all true or noise. Of each of the four shapes the comparison takes the call with the lowest ratio to the faster baseline in either of two rounds.
  Its lower limit is that ratio minus 0.08, rounded down to a multiple of 0.05. Another shape of the same group takes the place of the first one if it is lower by more than 0.05:

  | First shape | Iterations | Others of the group |
  |---|---|---|
  | Twelve axes of 2 | 2, or until nothing changes | 8, 10 or 13 axes of 2 |
  | 3^6 | 2, or until nothing changes | 3^7, 4^5 |
  | 8 x 4^4 | 1 | The same with the 8 as last axis, and 8 with 7^2, 7^3, 3^4, 4^3 or 2^8, or 2^8 with 8 |
  | 9^4 | 1 | 9^3, 8^4, 8^5, 10^4, 12^4 |

  **The search** had 336 calls and was run once before the limits were set, exploratory. The ratio is the lower one of two rounds against the faster baseline:

  | First shape | Its lowest | Lowest of the others | Taken | Limit |
  |---|---:|---|---|---:|
  | Twelve axes of 2 | 0.338 | 0.290, 13 axes of 2 | Twelve axes of 2, since the other one is lower by 0.048 | 0.25 |
  | 3^6 | 0.756 | 0.531, 3^7 | 3^7 | 0.45 |
  | 8 x 4^4 | 0.793 | 0.776, 8 x 7^3 | 8 x 4^4 | 0.70 |
  | 9^4 | 0.841 | 0.897, 10^4 | 9^4 | 0.75 |

  **The same 336 calls ran once more with the final module**, `nd_image-pass.so` with the hash `944ba201cf7f`, also exploratory:

  | First shape | Its lowest | Lowest of the others | The rule would take | With the limit |
  |---|---:|---|---|---:|
  | Twelve axes of 2 | 0.332 | 0.277, 13 axes of 2 | 13 axes of 2, since it is lower by 0.055 | 0.15 |
  | 3^6 | 0.740 | 0.525, 3^7 | 3^7 | 0.40 |
  | 8 x 4^4 | 0.779 | 0.770, 8 x 7^3 | 8 x 4^4 | 0.65 |
  | 9^4 | 0.835 | 0.896, 10^4 | 9^4 | 0.75 |

  We keep the comparisons and limits of the first run. They are as strict or stricter, and no limit moves because a later run was slower. So the study does not show the largest loss that we know: that is 0.277 at 13 axes of 2.

  All four taken are erosions along the last axis of images that are all false. The calls with several iterations go on until nothing changes, and 2 iterations took about as long. The review had such images only at some shapes, so it saw smaller losses.
  **The loss grows with the number of axes and we have not found its end**: 0.88, 0.56, 0.34 and 0.29 with 8, 10, 12 and 13 axes of 2. A dilation of an image that is all true loses about as much, also with one iteration: 0.81 at 8 x 7^3. Nothing in the patch was changed for this.
- The driver notes the functions of every call with all seeds before it takes the first time. Until then it looked at the first seed only, and another function with a later seed would have stopped a session halfway.
- **`documented.patch` made filling holes need more memory than today**: its copy of the mask went through a second array. One word of Python avoids that (`view` in place of `astype`), so `again` changed by this line. The code with `bits.patch` does not contain it.
  The two screens ran with the line as it was before. The study now compares the memory of the wheel, not of `again`, and has the numbers from a record.
- A loss of a control against the wheel is no longer called a control and blocks, see [Decisions](#decisions).
- Numbers that rest on a log and not on a record in this repository were taken out of the study and out of this plan. The plan keeps the lowest runs of the two screens behind the limits and those of the controls. They are exploratory and marked so.
