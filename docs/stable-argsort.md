# Stable argsort in NumPy

Patches: [argsort](../benchmarks/numpy_argsort/argsort.patch),
[sort of bytes](../benchmarks/numpy_argsort/bytesort.patch) ·
Proofs: [argsort](../AsIf/Optimizations/StableArgsort.lean) and [its steps as written in C++](../AsIf/Optimizations/RadixArgsort.lean),
[sort of bytes](../AsIf/Optimizations/CountingSort.lean) ·
[Tests](../tests/kernels/argsort.py) ·
[Plan](../benchmarks/argsort-plan.md)

```python
numpy.argsort(a, kind="stable")
numpy.lexsort((b, a))
```

A stable argsort lists the positions of the numbers in ascending order, and equal numbers in the
order of their positions. Only one list fits that description. So every correct algorithm
returns the same bytes, and NumPy is free to take the fastest one.

It takes timsort for all but `bool` and integers of 8 and 16 bits. That needs about `n log2 n` comparisons, and
each of them reads two keys through the list of positions. Many library functions wait for it:
`pandas.DataFrame.sort_values` with two keys, SciPy's `coo_array.sum_duplicates`,
`numpy.unique(return_index=True)`, `scipy.stats.kendalltau` and scikit-learn's ranking metrics.

The patch packs each number and its position into one 64-bit word and sorts the words by a few radix
passes:

```c
word[i] = leading_bits(key(v[i]) - lowest) << pbits | i;      /* pbits: enough for a position */
for (p = 0; p < passes; ++p)                                  /* 8 bits at a time, from the low end */
    for (i = 0; i < n; ++i)
        next[start[p][digit(word[i], p)]++] = word[i];
```

One million numbers need 32 bits of the key and four passes. No pass reads the keys again. If two keys
agree in all leading bits that fitted, the patch sorts that run of words again by the whole key.

<!-- TODO(lead): the results from the archived sessions: the calls, each library function, the default argsort
as the price of a stable order, and Polars. The next paragraph belongs to the result. Its three numbers are
from an exploratory run and must come from the archived sessions too. -->

**Status: tested, not yet timed in an official session.** The [plan](../benchmarks/argsort-plan.md) fixes the comparisons and limits. Numbers of speed on this page are from exploratory runs until then. The tables of the
sessions will follow here and [below](#what-gets-slower).

**Nearly sorted arrays of 512 to 5,000 numbers get slower.** In NumPy the worst of them took 14% longer (0.88 of the speed, for 512 numbers
that go up and then down). In a small C library with the same code 5,000 numbers in 32 sorted parts took 1.4 times as long (0.70), and in 64 parts 1.2 times (0.83). One million numbers in sixteen sorted chunks gain nothing (0.99). The patch
looks at the array twice before it leaves it to timsort, and the looks take that time.

### What gets slower

Sorted chunks put together are what many people use a stable sort for, and arrays of 512 to about 5,000
numbers of this kind lose. So do others of that length that are nearly sorted. Timsort finds the sorted runs
and merges them quickly. The patch needs time to see that it should leave the array to timsort. It rarely
takes the radix passes by mistake: of all arrays that the plan lists for this class, for 2 of 600 with small shifts.

<!-- TODO(lead): the table that `python3 -B benchmarks/argsort_evidence.py` prints for this class, with the
time of one array, and its worst ratio. The plan fixed the class and its limit of 0.70 before the sessions. -->

**Large arrays of sorted chunks can lose too, by the place of the code.** Timsort's merge has the same
instructions with and without the patch. NumPy's own build puts it at byte 48 of a cache line without the
patch and at byte 16 with it. With these places, arrays of sixteen sorted chunks got up to 10% slower. At
100,000 numbers the place explains that loss. At one million it explains the loss of the first input, most
of the second and little of the third:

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
places are 1.01, 0.98 and 0.96. This is a screen on one day and one machine, not an archived result. The
archived sessions put the merge at the same place in both builds, once at byte 48 and once at byte 16. NumPy
could give the merge a fixed place with one line, an alignment attribute of 64 bytes on that function (GCC
and Clang). In the screen byte 0 was the best place of the four for the two inputs of 100,000 that had lost,
but the worst for the other one, 6% behind byte 48. The patch does not contain that line.

What a user can do: if the chunks do not overlap, put them together in the order of their first elements.
Then the array is sorted, and `argsort` takes linear time with and without the patch. NumPy has no option
that asks for timsort.

Today NumPy takes a radix sort for the stable `argsort` and `lexsort` of `bool` and integers of 8 and 16
bits, which gains nothing from such chunks. For all other types it takes timsort, which merges them. The
patch changes only the numbers of 32 and 64 bits in the table below. The default `argsort` is another sort
and does not merge.

## What stays with timsort

- **Fewer than 512 elements.** With 300 random numbers radix would be 4.3x faster, in a small C library. We
  do not take that, because arrays of that length made of two sorted halves would lose (0.92), and eleven
  other shapes too.
- **Input that is sorted already, reversed, almost sorted or made of a few sorted parts.** Timsort takes
  linear time there. The patch first compares six pairs of neighbours over the whole length. If all are
  in order, or all in reverse order, and the pairs follow each other with at most one exception, timsort
  gets the array at once. If not, 8 or 16 short stretches show whether neighbours mostly go one way. If
  they do, a sample of 32 to 512 elements shows whether the whole array does, but for the borders of its
  parts, and then timsort gets the array too. A wrong guess costs time and does not change a result.
- **No memory.** If the allocation fails, the call falls back to timsort, which needs less, and
  not to an error.
- **More than 2^32 elements**, because the counts have 32 bits.

## Sorting bytes

`numpy.sort` of 8-bit integers has one possible result too, whether stable or not. NumPy has a radix sort for
them since 2019, but only `kind="stable"` selects it. The default kind compares: the vector code of
x86-simd-sort and Highway starts at 16 bits. A second patch counts how often each of the 256 values occurs
and writes each one as often. It needs no memory besides the table of 256 counts, so it cannot fail.

- `sort` takes this way from 192 elements on, for `int8`, `uint8` and `bool`, in both directions. Shorter
  arrays that are sorted already are faster with comparisons.
- The default `argsort` does not change. It may put equal bytes in any order, and the order that it gives
  today would change.
- Not included: `partition`, on which `median` and `percentile` wait. Counting would make them faster (20x for
  the median of 100,000 random bytes in a small test, 2.9x for smooth ones), but `partition` returns its two
  parts, and their inner order would change.

## Which types change

| Type | `argsort` stable, `lexsort` | `sort(kind="stable")` |
|---|---|---|
| `int32`, `uint32`, `int64`, `uint64`, `float32`, `float64`, `datetime64`, `timedelta64` | The patch | Not changed, timsort |
| `bool`, `int8`, `uint8`, `int16`, `uint16` | Not changed. NumPy has a radix sort for them | Not changed, radix |
| `float16`, `longdouble`, complex, strings, objects | Not changed, timsort | Not changed, timsort |

Where `longdouble` has 8 bytes, as on macOS with Arm and on Windows, it is the same type as `float64` and takes the same way.

The order is NumPy's own. All NaNs are equal and come last, whatever their sign and payload. -0 and +0 are
equal. NaT comes last. All three also hold for `descending=True`.

**Memory.** For one million `float64` the peak of a call grows from 12 to 16 bytes for each element, the
result included, and that of `lexsort` from 12 to 24. If one key is far away from all others, the first
round separates only that one, and the second round runs while the first still holds its words. Then the peak is 32,
and 40 in `lexsort` if that number is in a later key.

The patch asks `malloc` for one block of 8 bytes for each element, and of 16 if it needs a second round or a
second key. We do not choose its address. With glibc's defaults the first block of 128 KiB or more begins 16
bytes into a page, like every other array of that size. After it was freed, blocks up to that size come from
the heap, at any multiple of 16. In a test, the distance between the input and the result, modulo 4,096
bytes, moved the time of stock NumPy by 0 to 3%, and the ratio of the two builds hardly.

**New memory costs time.** A program that sorts once gets its memory from the system, page by page, and the
patch needs more of it than timsort. The sessions let the process keep its memory. Seven calls will run again
in processes that give it back after each call.

<!-- TODO(lead): the second table that `python3 -B benchmarks/argsort_evidence.py` prints. The plan fixed the
limit of 0.85 for these calls before we had timed any of them. -->

## On Arm, a screen

One run on an Apple M5 Pro on 2026-12-23, three inputs for each call, eight pairs, not archived. The same 32,010 random
answers as on x86-64 are equal to those of stock NumPy, and NumPy's own sort tests pass.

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

**Sorted rows lose there and hardly on x86-64.** This processor finds a sorted row of 512 in about 0.27 microseconds, and the
patch adds 0.04. We did not look into the two halves. The place of the merge may explain them, as above.

**This screen found a mistake.** The first version left out `longdouble` by comparing C types. On macOS and Windows that is
`double`, so `float64` stayed with timsort and gained nothing, with correct results and passing tests. Now only the size
decides. The code for Linux on x86-64 did not change by a byte. Windows was not tested.

## What is proved

[Lean](../AsIf/Optimizations/StableArgsort.lean), for lists of any length:

- `pass_stable`: one radix pass sorts by its digit and keeps the order of equal ones.
- `passes_stable`: passes from the low digit up sort by all digits together.
- `repair`: sorting each run of equal leading bits by the whole key gives the stable order by the whole key.
- `radix_eq`: the passes and the repair together return the list that a stable sort by the key returns.
- `floatKey_lt`, `dateKey_lt`: the key of a float or a date has the order of NumPy's comparison, for every
  bit pattern and both directions.
- `unstable_pass_differs`, `without_repair_differs`: two planted defects give another list.

[`RadixArgsort`](../AsIf/Optimizations/RadixArgsort.lean), from an independent audit, writes the steps of the C++ code: the words, the counters of 32 bits, the insertion sort and the recursion. `argsort_eq` shows
that they return what a stable sort by the key returns, for positions in any order and any rule that leaves a list to timsort, which is taken as stable.

[`CountingSort`](../AsIf/Optimizations/CountingSort.lean), for lists of bytes of any length: `counting_unique`
shows that whatever sorts the list returns what the counting sort returns, and `byteKey_lt` that its order is
that of signed or unsigned integers, up or down.

[`SortChain`](../AsIf/Optimizations/SortChain.lean) proves that a chain of stable sorts by single keys, which
is what `lexsort` runs, is one stable sort by all keys.

The proofs do not read the C++ code. They leave out memory, the width of the counters and the choice between
radix passes and timsort.

## Correctness

| Check | Covers | Does not cover |
|---|---|---|
| Lean, [the method](../AsIf/Optimizations/StableArgsort.lean) and [its steps](../AsIf/Optimizations/RadixArgsort.lean) | The method, the keys and their order for every type, the 32-bit counters, the recursion and the insertion sort. Timsort is taken as stable | The C++ text |
| `python3 -B tests/kernels/argsort.py keys` | The key in C++: all 2^32 words of `float32`, `int32` and `uint32`, and 40 million pairs of each 64-bit type, in both directions | Other pairs of 64-bit words |
| `python3 -B tests/kernels/argsort.py` | 20,000 random calls on each build, each with `argsort`, `lexsort` and `unique`, and with `sort` for bytes, also in place, with a stride, and masked: 18 types, axes, strides, byte orders, unaligned data, NaN payloads, both zeros, NaT, sorted parts, outliers. Ten arrays of more than 2^20 elements | It is a sample, on one machine |
| `python3 -B tests/kernels/argsort.py defects` | Thirteen defects planted in the C++ code must change an answer. An allocation that fails, radix passes from 32 elements on, radix passes for sorted input, and counting from one element on must not | |
| NumPy's own tests | Its own cases, and new ones in the patch, which compare with a sort in Python | |

These need a build of NumPy, so `make check` runs only the proof.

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
- The patch is for NumPy main at `5515fbb2`. It was tested on x86-64 with Linux and on Arm with macOS. The code
  uses no vector instructions and assumes nothing about the byte order.
- One thread, as in NumPy.
- `sort(kind="stable")` could use the same passes without positions. We did not try it.
- On x86 without AVX-512 the default sort of 16-bit integers compares too. The patches leave it as it is.
- Nothing was sent to the NumPy project.
