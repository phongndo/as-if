# Stable argsort in NumPy: plan

Written on 2026-12-23, before the runs. Exploratory screens on the same machine guided
it and are not evidence.

**Question.** `numpy.argsort(kind="stable")` and `numpy.lexsort` use timsort for numbers of 32 and 64 bits.
[`argsort.patch`](numpy_argsort/argsort.patch) uses radix passes over words that hold the leading bits
of a key and its position. A stable order is unique, so the results are equal. How much time does that
save per call, and in pandas, SciPy and scikit-learn?
[`bytesort.patch`](numpy_argsort/bytesort.patch) counts 8-bit integers where the default `numpy.sort` compares
them. How much time does that save, for arrays and for images?

## Builds

[`build.sh`](numpy_argsort/build.sh) builds NumPy main at `5515fbb2` with GCC 14, which NumPy's own wheels
use too, and with NumPy's release flags and default dispatch. Only the core library differs. It writes a
list of hashes last. The driver refuses other libraries, and libraries made from another patch or script.
Each part records the list. The reader requires that the timed libraries are on it, and that it names the
committed patch, script and versions.

| Arm | Meaning |
|---|---|
| `stock` | NumPy as it is |
| `radix` | With `argsort.patch` and `bytesort.patch` |
| `default` | `stock`, called without `kind="stable"`. This is x86-simd-sort with AVX-512 |
| `avx2` | The same with AVX2, because `NPY_DISABLE_CPU_FEATURES` turns AVX-512 off |
| `polars` | The stable sort of Polars 2.2.0 on one thread, another library |
| `existing` | `stock`, called with `kind="stable"`, for bytes. This is the radix sort that NumPy has |

**Two layouts.** Timsort's merge has the same instructions in both arms, but where it begins in a cache line
depends on the code before it. In a plain build it begins at byte 48 for `stock` and at byte 16 for `radix`.
In an exploratory run of plain builds `radix` was 5% to 10% slower on sixteen sorted parts, for two of three
inputs of 100,000 numbers and for all three of one million. We also built both arms with the merge at bytes
0, 16, 32 and 48. There `stock` differed from itself by 8% to 13%. At equal places the arms differed by at
most 2% for 100,000 numbers. For one million they differed by up to 6%, see below. So
[`layout.py`](numpy_argsort/layout.py) sets the place of every function in the sort's file, the same in both
arms: 48 in the first layout, a good place for the merge with most inputs, and 16 in the second, a bad one.
A function with a loop that needs 32 or 64 bytes of alignment begins at the next lower multiple of that. The
build stops if a function begins at different places in the two arms. The second layout also links another
object first. **So neither arm is timed exactly as a plain build places it.**

**Baselines.** `stock` is the strongest implementation of the same function that we know. NumPy compiles
timsort and the sort of bytes once for all processors, so AVX-512 and AVX2 make no difference to it. The other
four arms are reported and decide nothing:

- `default` and `avx2` show what a stable order costs. They need not keep the order of equal keys, so they
  run only on keys that are all different, where the answer is the same.
- `polars` sorts the same table by the same two keys. It uses one thread, as the others do. By default it
  would use all.
- `existing` is what a user can write today to get the same result.

## Workloads

- **`calls`**, cells that the patch changes: `argsort` of 100,000 and one million random numbers of the
  types `float64`, `int64`, `float32`, `int32` and `datetime64`, four million `float64`, 100 different
  values, one key far from the others, 1% NaN, rows and arrays of 512 to 10,000 elements,
  `descending=True`, `lexsort` with two and three keys, and `unique` with `return_index` and
  `return_inverse`.
- **`calls`**, kept cells, which the patch leaves to timsort: fewer than 512 elements, and sorted, reversed,
  equal and almost sorted input, falling integers with ties, two sorted halves, a sorted array with a sorted
  tail, and the class of nearly sorted input below. `intersect1d` belongs here, since it joins two
  sorted arrays. They can only lose.
- **`bytes`**, 8-bit integers: `sort` of random, sorted, reversed, signed, boolean and equal arrays from 192
  to ten million elements, the rows and the columns of a grey image of 1080 x 1920, and `unique` with counts.
  Kept cells: rows of 10, 50 and 96. Two of them are controls, see Decisions.
- **`programs`**: unmodified library functions. `DataFrame.sort_values` with two keys and with one stable
  key, a frame that is sorted already, `sort_index` of a frame with two index levels, scikit-learn
  `roc_auc_score` and `average_precision_score`, SciPy `coo_array.sum_duplicates` and `kendalltau`. The
  data are random numbers of usual shapes.
- pandas is version 3.1.2, because 3.1 is the first that hands numbers to `numpy.lexsort`. Older ones
  turn each key into codes first, and gain less.
- **`calls`**, cells with new memory (`new-...`): see below.

## Memory

**The workers keep their memory**, as those of the [running sums](accumulate-plan.md) do and with the same
limits. A worker frees its last result before the next call, and glibc gives nothing back to the system
(`MALLOC_MMAP_THRESHOLD_` 1 GiB, `MALLOC_TRIM_THRESHOLD_` 4 GiB, for all arms). The driver counts the page
faults of each block. If an arm has more than 64 in more than 3 of the 30 blocks of a comparison, the part
fails, whatever its times are. The manifest holds the counts, and the reader checks them again.

Our first driver did not do this, and an exploratory run on 2026-12-23 showed why it must. Its worker held
the last result during the next call, so results took turns in two places, and glibc gave one of them back
each time. Every second call took 0.11 to 0.13 ms longer for a result of 1.6 MB. `stock` had made one call
more at the start, so it was slow whenever the patch was fast. The run gave 0.65 for `rows-tail-1000` and
1.22 for `rows-shuffled-1000`. Fast calls against fast ones gave 0.95 for both.

**That hides a cost.** A program that sorts once gets new memory, and the patch needs more of it than
timsort. So seven calls run once more in processes of their own, where glibc gives back every block of 128
KiB or more (`new-...`): `argsort` of one million random numbers, of one with an outlier, of sorted ones and
of sixteen sorted parts, `lexsort` with two keys, and the rows `tail` and `parts`. Here each arm must have
more than 64 page faults in every block, or the part fails. Their limit is 0.85. We set it before we had
timed any of them.

## The choice between timsort and radix, and shapes that did not shape it

The patch looks at a few elements and leaves the array to timsort if it seems to be sorted in long runs. A
wrong guess costs time. We chose the limits of this rule on about 60 shapes, in seven versions. Version 8 is
the last. We wrote down the following shapes before it was built, and time it on them once, with 300, 1,000,
5,000, 100,000 and one million `float64`. A shape that ends below 0.95 of the speed of stock NumPy is listed
here with its number, and we do not change the rule again. After writing the list and before any timing we
made the sample larger from 32,768 elements on instead of 65,536, because of shapes that are not on the
list. The rule was timed with radix passes from 256 elements on. With 300 elements twelve of the shapes that
shaped the rule lost, two sorted halves among them (0.92), and so did `organ` (0.91). So the limit went up
to 512, the only change after a timing. It takes the gain on 300 random numbers away (4.3x) and leaves the
choice from 512 on as it was. We then timed all shapes again around the new limit.

| Shape | Input |
|---|---|
| `runs` | Sorted runs of random length, 16 or so |
| `noise` | A sorted array, 1% of it replaced by random numbers |
| `sawtooth` | Ten teeth, each the same integers in order |
| `organ` | Integers going up, then down |
| `blocks` | A sorted array in which five pairs of blocks changed places |
| `rounded` | Normal numbers rounded to two decimals, in random order |
| `stamps` | Times of events, most of them a little late or early |
| `walk` | A random walk |
| `sine` | Seven cycles of a noisy sensor |
| `alternate` | Two sorted arrays, element by element in turn |
| `groups` | The sorted times of about 50 users, one user after the other |
| `zipf` | Integers with a Zipf distribution, in random order |
| `spikes` | Zeros with 1% random numbers |
| `falling` | `noise` from its end to its start |

Some have relatives among the shapes that did shape the rule: `organ`, `stamps`, `blocks`, `runs` and
`spikes`. The others do not.

**Result**, 2026-12-23, in a small C library with NumPy's timsort and the patch's code: speed of the patch over
timsort. Above 1 is faster, bold is below 0.95. The shapes that did not shape the rule:

| Shape | 512 | 1,000 | 5,000 | 100,000 | 1,000,000 |
|---|---|---|---|---|---|
| `runs` | 1.32 | 1.27 | 1.01 | 1.01 | 1.01 |
| `noise` | 0.99 | 1.00 | 1.01 | 0.98 | 1.01 |
| `sawtooth` | 0.99 | 0.97 | 1.00 | 0.98 | 0.99 |
| `organ` | **0.91** | **0.92** | **0.91** | 1.00 | 1.09 |
| `blocks` | 1.00 | 1.00 | 1.00 | 0.98 | 1.03 |
| `rounded` | 2.87 | 3.58 | 5.71 | 7.05 | 7.29 |
| `stamps` | 1.61 | 1.62 | 2.24 | 2.27 | 1.62 |
| `walk` | 2.30 | 2.63 | 5.32 | 6.24 | 6.10 |
| `sine` | 3.15 | 3.59 | 5.13 | 6.38 | 7.35 |
| `alternate` | 1.27 | 1.57 | 1.83 | 2.02 | 2.12 |
| `groups` | 2.26 | 2.13 | 0.99 | 0.99 | 1.00 |
| `zipf` | 1.84 | 1.94 | 3.18 | 3.69 | 3.98 |
| `spikes` | 1.00 | 1.00 | 1.01 | 1.04 | 1.00 |
| `falling` | 0.99 | 1.00 | 1.00 | 1.02 | 1.01 |

**Known losses.** Of the shapes above only `organ` ends below 0.95, up to 5,000 elements. An earlier run
gave it 0.95 at 1,000 and 1.02 at 5,000, so single numbers vary by about a tenth. Of the 51 shapes that
shaped the rule, 12 do at some length:

| Shape | 512 | 1,000 | 5,000 | 50,000 | 1,000,000 |
|---|---|---|---|---|---|
| `sorted` | 0.96 | 0.97 | 1.00 | 0.98 | **0.84** |
| `equal` | **0.94** | 0.99 | 1.00 | **0.93** | **0.84** |
| `3 parts` | **0.92** | 1.01 | 0.98 | 1.00 | 0.99 |
| `4 parts` | **0.90** | **0.94** | 0.95 | 0.98 | 1.01 |
| `8 parts` | **0.89** | **0.94** | **0.95** | 0.97 | 0.99 |
| `16 parts` | 0.97 | 0.95 | **0.93** | 0.99 | 1.00 |
| `32 parts` | 1.66 | 1.42 | **0.70** | 0.99 | 1.01 |
| `tail 0.01` | **0.89** | **0.95** | 0.97 | 1.00 | 1.01 |
| `tail 0.05` | **0.93** | 0.97 | 0.99 | 1.00 | 1.00 |
| `64 parts` | 2.01 | 2.05 | **0.83** | 1.01 | 0.99 |
| `128 parts` |  |  | **0.88** | 1.01 | 0.99 |
| `256 parts` |  |  | 1.73 | **0.94** | 0.99 |

`k parts` is a sorted array cut into k equal parts, which are put in a random order. `k chunks` are k arrays
that are each sorted, one after the other. `tail` is a sorted array and then unsorted elements, the given
share of all. With 511 elements, where the old path stays, no shape is below 0.95. With 513 `organ`, `4
parts`, `8 parts`, `tail 0.01`, `tail 0.05` are. `sorted` and `equal` are decided after twelve elements, so
their 0.84 at one million is probably noise. `reversed` got 1.47 in the same run.

## Nearly sorted input, a class with its own limit

**The class**: keys that consist of 3 to 64 long sorted runs in a wrong order, sorted keys with small
disorder, and keys that go up and then down, in arrays of 512 to 5,000 elements. The patch looks at such an
array twice before it leaves it to timsort, and timsort needs only a few microseconds for it. On a few
shapes the patch takes the radix passes, which are slower there. In the cells below it did so for 2 of 600
arrays of `jitter` and no other. Both are costs of the method.

| Cell | Input |
|---|---|
| `rows-shuffled-1000` | 16 sorted parts of 1,000 numbers in a random order |
| `rows-jitter-1000` | Sorted numbers with small random shifts |
| `rows-swapped-1000` | Sorted numbers, some of which changed places |
| `rows-tail-1000` | Sorted numbers, then 1% that are not |
| `rows-parts-5000` | 32 sorted parts of 5,000 numbers in a random order |
| `rows-organ-512`, `-1000`, `-5000` | Integers going up, then down |

**We wrote this class on 2026-12-23, after exploratory runs had shown losses down to 0.70 of the speed of
stock NumPy, and before any official part.** A cell is in it because of what the input is, and `swapped` had
not lost. But we chose 32 parts at 5,000 and `organ` as examples because they were the worst in the C
library. A cell of the class blocks if at least two of the six cells of one session have a median below
0.70, or if the median over both sessions is below 0.70. The study gives every ratio of the class in its
first table, straight after the gains, with the time of one array, and names the worst ratio in the sentence
that states the result.

**Large arrays are not in the class**, because the patch adds almost nothing to them: 23,000 instructions to
a call of `argsort-shuffled-1000000`, 0.05%. That cell keeps the limit of 0.95, though we cannot explain all
of its losses in one test. With NumPy's own places of the code it was 5% to 10% slower on three inputs. With
the merge at four places, equal in both arms, the medians were 1.01, 0.98 and 0.96, and the lowest single
ratio 0.94. We had fixed before the test that the median must be 0.97 or more and no ratio below 0.95, so
the third input fails. The same library differed by 5% to 7% from process to process there. The repaired
driver, which times both arms in turn at the places it sets, gave 0.97 to 1.00. At 100,000 elements the
medians were 1.00, and no ratio was below 0.99.

## Protocol

[Paired blocks](README.md), 30 per comparison, two layouts of the library, three seeds, a
fresh copy of the libraries for each seed, equality of the digest of every result, sessions
on CPU 11 and then CPU 14 at one revision.

A session runs in [parts](parts.py), 32 for `calls`, 8 for `bytes` and 26 for `programs`, so that a part lasts
less than a minute. A part holds a share of the calls in one layout, with all three seeds and all baselines. All limits hold for each part by
itself. A part is repeated only if the driver rejects it for its host, and the archive lists each rejection.

One process cannot hold two builds of NumPy. Each library has a worker process on the measuring
CPU, which waits while another one works. The worker takes the time, so the pipe is not in it.
It also reports how long it waited for the CPU meanwhile. The limit is 1%, as for the driver.

```sh
python3 -B benchmarks/parts.py .local/results/argsort-calls-11 32 -- \
    python3 -B benchmarks/argsort.py calls --cpu 11
```

## Decisions

- **Primary**, `radix` against `stock`: `argsort` of 100,000 and one million `float64` and of one million
  `int64`, `lexsort` of one million elements with two keys, `sort_values` with two keys for 100,000 and one
  million rows, and `sum_duplicates` of one million entries. For bytes: `sort` of 100,000 random ones and of
  the rows of the image. A comparison counts if the 95% interval of each
  of its six cells lies above 2, in both sessions.
- **A loss blocks graduation** if at least two of the six cells of one session have a median below 0.95, or
  below 0.85 with new memory, or below 0.70 in the class of nearly sorted input. The changed patch then
  needs a new plan and new sessions. One such cell alone does not block and is listed.
- **The kept cells can only lose, so a second rule holds for them and for the cells with new memory**: a
  median over all twelve cells below the same limit blocks too.
- **Two controls**: `bytes-sorted-50` and `bytes-sorted-96`. Below 192 elements the patch adds one test of
  the length to the old code. In nine processes for each arm a call took 4,708,644 instructions with `stock`
  and 4,729,038 with the patch for rows of 50 (0.43% more), and 5,751,694 and 5,767,316 for rows of 96
  (0.27% more). In an exploratory run with the repaired driver the time of `stock` alone varied by 39% from
  process to process for rows of 50, and the ratio went from 0.87 to 1.34. Rows of 96 got 0.95 to 1.16. We
  do not know why. So these two are reported and decide nothing. The rows of 10 sorted bytes take 1.45% more
  instructions and stay kept cells, as do the random rows.
- **There are no other controls.** Every kept cell runs the new test of the length, though timsort itself has equal
  instructions in both arms.
- **Expected**, from exploratory runs: 10x to 14x for `argsort` of 100,000 numbers or more in random order,
  10x or more for `lexsort` with two keys, 5x for `sort_values` with two keys, 7x for `sum_duplicates`, 40x
  for the rows of the image and 100x for random bytes. `unique` with `return_inverse` of 100,000 numbers
  gained nothing. Kept cells of `calls` outside the class between 0.97 and 1.05. The repaired driver ran
  once with a part of the cells and nine blocks. In the class it gave 0.95 for `shuffled` and `jitter`, 0.94
  for `tail`, 1.00 for `swapped`, 0.97 for `parts`, and 0.88, 0.93 and 0.95 for `organ` of 512, 1,000 and
  5,000. `argsort-shuffled-1000000` got 0.99, between 0.97 and 1.00. The small C library had 0.70 for
  `parts`. With new memory it gave 11.6x for random numbers, 5.2x with an outlier, 8.2x for `lexsort`, 0.99
  for sorted numbers and for sixteen sorted parts, 0.97 for `tail` and 0.98 for `parts`. `reversed` and
  `sorted` run timsort in both arms. We expect 1.00 there and claim no gain.
- **Moved cells.** After an exploratory run in which `argsort-reversed-1000000` lost, we moved the other kept
  arrays from one million elements to 100,000, where the times vary less. `sorted`, `reversed` and `shuffled`
  stay at both lengths.
- **The gain in a library function is smaller than in the call**, because the function does other work. All
  are reported. Only the primary cells carry the claim.
- **Not claimed**: that the patches beat `default`, `avx2`, `polars` or `existing`. We report who is faster.

## A change before the first session

On 2026-12-23, before any official part, a screen on Arm showed that `argsort.patch` left `float64` to timsort where
`longdouble` is `double`. One condition was removed from the patch. The build script wrote the same four libraries as before,
byte for byte, so all exploratory numbers above hold for the changed patch.

Later that day, also before any official part, a check of another study's driver showed that its workers moved their own heap. They read the
scheduler's counters as text before and after each block, and the memory for that depends on how many digits the numbers have. In processes with the
same calls a longer text moved a result of 128 KiB by 16 bytes. The worker here did the same. It now opens the file once
and reads it into a small object, which moved nothing in that check. Seeds, cells, limits and decisions stay as they were.

## Excluded

- Other processors and compilers, and more than one thread. The [page](../docs/stable-argsort.md#on-arm-a-screen) has a screen on Arm that decides nothing.
- `sort(kind="stable")` without positions, which the patch does not touch, and types other than those named.
- More than four million elements, where one block takes seconds.
- Memory. The [page](../docs/stable-argsort.md) gives the peaks.
