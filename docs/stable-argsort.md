# Stable argsort in NumPy

Patches: [argsort](../benchmarks/numpy_argsort/argsort.patch),
[sort of bytes](../benchmarks/numpy_argsort/bytesort.patch) ·
Proofs: [argsort](../AsIf/Optimizations/StableArgsort.lean) and [the model with finite counters](../AsIf/Optimizations/RadixArgsort.lean),
[sort of bytes](../AsIf/Optimizations/CountingSort.lean) ·
[Tests](../tests/kernels/argsort.py) ·
[Plan](../benchmarks/argsort-plan.md)

```python
numpy.argsort(a, kind="stable")
numpy.lexsort((b, a))
```

**CLM-125c.** The Lean model returns the same index permutation as a stable
sort by the full key, assuming a stable fallback. Equal keys keep the
incoming order of indices. For `argsort` this is increasing index order.
For a later key of `lexsort` it is the order from the preceding sort.
These conditions determine one permutation, even for ties between signed
zeros or between NaNs. The C++ implementation has separate tests.

In the NumPy revision studied, stable argsort takes timsort for all but `bool` and integers of 8 and 16 bits. On random data that needs about `n log2 n` comparisons, and
each of them reads two keys through the list of positions. Many library functions wait for it:
`pandas.DataFrame.sort_values` with two keys, SciPy's `coo_array.sum_duplicates`,
`numpy.unique(return_index=True)`, `scipy.stats.kendalltau` and scikit-learn's ranking metrics.

The patch packs a key prefix and the position in the incoming list into
one 64-bit word. Its passes have this structure.

```c
for (i = 0; i < n; ++i)
    word[i] = leading_bits(key(v[tosort[i]]) - lowest) << pbits | i;
for (p = 0; p < passes; ++p) {                               /* 8 key bits at a time */
    for (i = 0; i < n; ++i)
        next[start[p][digit(word[i] >> pbits, p)]++] = word[i];
    swap(word, next);                                        /* after each pass */
}
```

The low `pbits` encode the slot in `tosort`. At one million elements that is
20 bits, leaving an initial sort of at most 32 key bits in at most four
passes under the patch's policy. The passes read only the words. If some
bits were omitted, the patch maps slots back to indices and sorts each run
with the same prefix again by the whole key.

**Exploratory only.** No accepted timing session supports a speed claim.
The ratios below are historical screens without a retained session archive.
The [plan](../benchmarks/argsort-plan.md) gives the comparisons and limits.
The [slow cases](#what-gets-slower) remain relevant even when a faster case
looks promising.

**Some nearly sorted arrays of 512 to 5,000 numbers got slower.** In NumPy the worst of them took 14% longer (0.88 of the speed, for 512 numbers
that go up and then down). In a small C library with the same code 5,000 numbers in 32 sorted parts took 1.4 times as long (0.70), and in 64 parts 1.2 times (0.83). One million numbers in sixteen sorted chunks gain nothing (0.99). The patch
can inspect the input twice before falling back to timsort. The screen did
not isolate the cost of these checks.

### What gets slower

The same screen found losses for concatenated sorted chunks. Timsort can
merge the sorted runs. The patch first looks for runs and can miss them.
In the reported screen it took the radix path for 2 of 600 arrays with
small shifts.

**Large arrays of sorted chunks also showed losses.** Timsort's merge had the same
instructions with and without the patch. NumPy's own build puts it at byte 48 of a cache line without the
patch and at byte 16 with it. With these places, arrays of sixteen sorted chunks got up to 10% slower. At
100,000 numbers the gap largely disappeared when both builds put the merge
at the same offset. At one million a gap remained for some inputs.

| Numbers | Input | Speed of the patch over NumPy, NumPy's own places | The same, merge at equal places |
|---|---|---|---|
| 100,000 | 1 | 1.01 | 1.00 to 1.02 |
| 100,000 | 2 | 0.91 | 1.00 to 1.02 |
| 100,000 | 3 | 0.93 | 0.99 to 1.02 |
| 1,000,000 | 1 | 0.93 | 0.96 to 1.03 |
| 1,000,000 | 2 | 0.90 | 0.96 to 1.00 |
| 1,000,000 | 3 | 0.95 | 0.94 to 1.00 |

The last column gives the lowest and the highest ratio at four places. At one million the same library took
5% to 7% longer in some processes than in others, so single ratios say little there. The medians of the four
places are 1.01, 0.98 and 0.96. The [build script](../benchmarks/numpy_argsort/build.sh)
and [plan](../benchmarks/argsort-plan.md#builds) specify paired layouts
with the merge at the same place in both builds, once at byte 48 and once at byte 16. NumPy
could give the merge a fixed place with one line, an alignment attribute of 64 bytes on that function (GCC
and Clang). In the screen byte 0 was the best place of the four for the two inputs of 100,000 that had lost,
but the worst for the other one, 6% behind byte 48. The patch does not contain that line.

At the tested revision NumPy takes a radix sort for the stable `argsort` and `lexsort` of `bool` and integers of 8 and 16
bits, which gains nothing from such chunks. For all other types it takes timsort, which merges them. The
patch changes only the numbers of 32 and 64 bits in the table below. The default `argsort` is another sort
and does not merge.

## What stays with timsort

- **Fewer than 512 elements.** A small C library screen reported a ratio
  of 4.3 for 300 random numbers and 0.92 for two sorted halves of the same
  total length, with losses for eleven other shapes too.
- **Input that looks sorted, reversed, almost sorted or made of a few sorted parts.** This is
  a heuristic. The patch first compares six pairs of neighbours over the whole length. If all are
  in order, or all in reverse order, and the pairs follow each other with at most one exception, timsort
  gets the array at once. If not, 8 or 16 short stretches show whether neighbours mostly go one way. If
  they do, a sample of 32 to 512 elements shows whether the whole array does, but for the borders of its
  parts, and then timsort gets the array too. In the model either route
  gives the same result.
- **No memory for the temporary words.** The patch returns the result of timsort,
  which can itself fail.
- **At least 2^32 elements**, because the counts have 32 bits. The patch
  also falls back above `NPY_MAX_INTP / 16` to bound the allocation size.

## Sorting bytes

`numpy.sort` of 8-bit integers has one possible result too, whether stable or not. NumPy has a radix sort for
them since 2019, but only `kind="stable"` selects it. The default kind compares: the vector code of
x86-simd-sort and Highway starts at 16 bits. A second patch counts how often each of the 256 values occurs
and writes each one as often. The loop uses a local table of 256 counts.

- The default `sort` takes this way from 192 elements on, for `int8`, `uint8` and `bool`, in both directions
  after the existing vector dispatch declines the call. The patch's tests order
  noncanonical `bool` bytes by their raw unsigned value. Shorter
  arrays that are sorted already are faster with comparisons.
- The default `argsort` does not change. It may put equal bytes in any order, and the order that it gives
  today would change.
- The patch excludes `partition`, used by `median` and `percentile`.
  An exploratory test of counting for the median reported factors of 20
  for 100,000 random bytes and 2.9 for smooth ones. Sorting would change
  the order within the two parts returned by `partition`.

## Which types change

| Type | `argsort` stable, `lexsort` | `sort(kind="stable")` |
|---|---|---|
| `int32`, `uint32`, `int64`, `uint64`, `float32`, `float64`, `datetime64`, `timedelta64` | The patch | Not changed, timsort |
| `bool`, `int8`, `uint8`, `int16`, `uint16` | Not changed. NumPy has a radix sort for them | Not changed, radix |
| `float16`, `longdouble`, complex, strings, objects | Not changed, timsort | Not changed, timsort |

The `longdouble` row assumes more than eight bytes. When it uses the
eight-byte binary64 representation, the patch selects the same route as
`float64`.

The order is NumPy's own. All NaNs are equal and come last, whatever their sign and payload. -0 and +0 are
equal. NaT comes last. All three also hold for `descending=True`.

**Memory.** In the [patch](../benchmarks/numpy_argsort/argsort.patch),
`PyMem_RawMalloc` requests 8 bytes per element if the indices are still
in identity order and have eight bytes each. Then the result buffer
holds one of the two word arrays. Otherwise it requests 16 bytes per
element. Counting an eight-byte result, the top-level storage is thus 16
or 24 bytes per element on this path, before allocator overhead, count
tables and input copies. For a single distant outlier almost all keys can
need a second sort while the first allocation remains live. With another
16 bytes per remaining element those totals approach 32 or 40. This
example gives no general peak bound for nested repairs.

**New memory costs time.** A program that sorts once gets its memory from the system, page by page, and the
patch needs more of it than timsort. The [plan](../benchmarks/argsort-plan.md) separates memory reuse from calls
in processes that give memory back after each call. There is no accepted comparison here.

## On Arm, a screen

One run on an Apple M5 Pro on 2026-12-23 used three inputs for each call and
eight pairs. The account reports 32,010 matching answers and passing NumPy
sort tests. No log survives here, and the current driver has a different
default count.

| Call | Speed of the patch over NumPy |
|---|---|
| `argsort` of one million `float64`, `int64`, `float32`, `int32`, `datetime64` | 14.8 to 22.2 |
| `argsort` of 100,000 `float64` | 12.4 to 12.6 |
| `argsort` of rows of 512 and 1,000 `float64` | 5.7 to 7.6 |
| `lexsort` of one million with two keys | 20.6 to 21.0 |
| `sort` of 100,000 random bytes, rows of an image | 97 to 100, 31 to 32 |
| Sorted rows of 512 and 1,000 | **0.88 and 0.90** |
| `organ`, `tail`, `shuffled` and `parts` with 512 to 5,000 | 0.90 to 0.95 |
| Two sorted halves of 100,000 | 0.90 to 0.92 |

**Sorted rows lost in this screen.** Sorting a row of 512 reportedly took about 0.27 microseconds, and the
patch adds 0.04. We did not look into the two halves. The place of the merge may explain them, as above.

**This screen found a mistake.** The first version excluded `longdouble` by
comparing C types. Where it aliases `double` this also excluded `float64`.
Matching results alone could not detect the unintended fallback. The patch
now checks type category and size. Windows was not tested.

## What is proved

[Lean](../AsIf/Optimizations/StableArgsort.lean), for lists of any length:

- `pass_stable`: one radix pass sorts by its digit and keeps the order of equal ones.
- `passes_stable`: passes from the low digit up sort by all digits together.
- `repair`: sorting each run of equal leading bits by the whole key gives the stable order by the whole key.
- `radix_eq` assumes distinct incoming indices, a positive radix and enough
  digits, a partition that keeps equal prefixes together and a stable
  full-key sort within each part. Then the resulting list equals a stable
  sort by the key.
- `floatKey_lt` and `dateKey_lt` equate key order to the modeled comparison
  for float words and sign-adjusted 64-bit date words in both directions.
  `RadixArgsort.intKey_lt` and `dateWord_lt` start from integer and date
  words before the sign adjustment.
- `unstable_pass_differs`, `without_repair_differs`: two planted defects give another list.

[`RadixArgsort`](../AsIf/Optimizations/RadixArgsort.lean) models packed
64-bit words, counts and scatter positions modulo 2^32, insertion sort
for runs of up to 16 and recursion on longer runs. `argsort_eq` requires
distinct indices in any order, keys bounded by a common `top < 2^64`
and recursion fuel at least the input length. For any prior buffer contents
and any fallback decision, it proves equality to stable merge sort. The
model uses that sort for the fallback itself. It keeps the radix path below
2^32 elements so the counters fit.

Three examples show why the conditions matter. `without_repair_differs`
keeps two keys with the same prefix in the wrong order. `insertLate_differs`
reverses equal keys by changing the tie rule. `narrow_counter_differs`
wraps a one-bit counter on two equal digits.

[`CountingSort`](../AsIf/Optimizations/CountingSort.lean) proves in
`counting_unique` that a sorted permutation agrees with counting sort
for a bounded key with an inverse. `byteKey_lt` gives the signed or unsigned
order, up or down.

[`SortChain`](../AsIf/Optimizations/SortChain.lean) proves that a chain of stable sorts by single keys, which
is what `lexsort` runs, is one stable sort by all keys for distinct incoming
indices and a total preorder for each key.

The proofs leave open whether the C++ implements the model, including
allocation, aliasing when the implementation reuses the index buffer,
temporary writes of 16 bytes in counting sort and the behavior of timsort.
They give no bound on how often the dispatch heuristic chooses the faster sort.

## Correctness

| Check | Covers | Does not cover |
|---|---|---|
| Lean, [the method](../AsIf/Optimizations/StableArgsort.lean) and [its steps](../AsIf/Optimizations/RadixArgsort.lean) | Model of the key orders, counters, recursion and insertion sort under the hypotheses above | C++ and compiler |
| `python3 -B tests/kernels/argsort.py keys` | [Adjacent comparisons](../tests/kernels/argsort_keys.cpp) over all 2^32 words of `float32`, `int32` and `uint32`. 40 million biased pairs per type and direction for `float64`, `int64`, `uint64` and `datetime64` | Assumes 64-bit `long`. No separate `timedelta64` pair sweep or exhaustive sorts |
| `python3 -B tests/kernels/argsort.py` | 20,000 random cases per build by default and ten large cases. Compares digests of `argsort`, `lexsort`, the index and inverse from `unique` and byte sorts over varied layouts and values including NaNs, both zeros, NaT, sorted parts and outliers | Sample. Does not compare the values returned by `unique` |
| `python3 -B tests/kernels/argsort.py defects` | Thirteen defects must differ from stock. Four changes including forced allocation failure must agree | A subprocess killed by a signal counts as a difference too |
| NumPy's own tests | Its own cases, and new ones in the patch, which compare with a sort in Python | |

These are checks supplied with the study. There is no retained execution
record here for the full key sweep. `make numpy-argsort` needs a separate
[NumPy build](../benchmarks/numpy_argsort/build.sh). Of these checks,
`make check` runs only the proof.

## Prior art

The method is old. Radix passes over pairs of key and position are textbook material, and NumPy has had a
radix sort for 16 bits since 2019 ([12586](https://github.com/numpy/numpy/pull/12586)). Other work on the same
functions, as of 2026-12-23: a faster `lexsort` of integers by packing several keys into one
([26434](https://github.com/numpy/numpy/pull/26434), closed), new loops for `lexsort`
([33247](https://github.com/numpy/numpy/pull/33247), open), vector instructions for the default `argsort` of
dates, which is not stable ([33268](https://github.com/numpy/numpy/pull/33268), open), and `unique` with
`return_index` by hashing ([30496](https://github.com/numpy/numpy/pull/30496), open), which would replace the
sort there. We searched NumPy's issues and pull requests for "radix", "argsort", "lexsort", "timsort",
"x86-simd-sort" and "highway", and found no radix sort for the stable `argsort` of 32 and 64 bits. That does
not show that there is none.

For bytes, the pull request that brought the radix sort left the default kind for later. We found no later
issue or pull request about it under "uint8", "int8", "counting sort" and "radixsort", and none about 8 bits
in x86-simd-sort and Highway.

## Limits

- **No gain is claimed where timsort runs with and without the patch**, as for sorted and reversed input.
  Two exploratory sessions did show gains and losses there. They came from the driver, which let one build
  get new memory while the other one kept its own. The [plan](../benchmarks/argsort-plan.md#memory) tells
  how. No number on this page is from those sessions.
- **The place of the code matters as much as some of these ratios.** Arrays of sorted chunks took stock
  NumPy up to 13% longer when the merge began at another place in a cache line. Any patch moves it by
  accident. [Above](#what-gets-slower) is what this patch did. Another compiler, or another change to the file, can
  turn it around.
- The patch is for NumPy main at `5515fbb2`. The study reports tests on
  x86-64 with Linux and Arm with macOS. Neither establishes big-endian
  coverage. The source uses no explicit vector intrinsics.
- One thread, as in NumPy.
- `sort(kind="stable")` could use the same passes without positions. We did not try it.
- On x86 without AVX-512 the default sort of 16-bit integers compares too. The patches leave it as it is.
- Nothing was sent to the NumPy project.
