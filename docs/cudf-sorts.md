# Sorts by several keys, floats and nulls in cuDF, with one word for each key

[Kernels and driver](../benchmarks/cudf_sorts/batch.py) ·
[Proof of the words](../AsIf/Optimizations/PackedKey.lean) ·
[Proof against libcudf's comparator](../AsIf/Optimizations/NullableKey.lean) ·
[Evidence](../benchmarks/cudf_sorts_evidence.py)

```python
df.sort_values(by=["a", "b"])  # a sort by several columns
s.sort_values()  # a sort of floats, or of a column with nulls
```

cuDF is the data frame library of NVIDIA's RAPIDS. It has a radix sort for one numeric column without nulls. Several columns, or one column with nulls, go to a merge sort of row
numbers with a comparator that reads the rows. A float is widened to a pair of a row number and the float before the radix sort, so that NaN comes last. **This study is mostly about that default:** a sort by two i32 keys is 4.60 times as fast as the release or more at 2^22 rows, but only 1.15 times
as fast as what a user can already write with CuPy.

**Question.** Can these calls take the radix sort with one plain word for each key, and return the same words?

**Result.** Yes, in three sessions on one kind of card, a Tesla T4. **The arms are kernels that stand for a change in libcudf. libcudf itself was not built with it.** They run in Python around the released
libcudf 26.12.0 and its own radix sort, and replace a function of cuDF for the time of a call.

- For two i32 keys at 2^22 rows the kernels ran 4.60 to 4.68 times as
  fast as the release. Only the [third session](../benchmarks/evidence/cudf-sorts-limits-t4.tar.gz)
  tested the faster user alternative of packing both keys into one
  int64. The 1.15× result against that alternative has no repeat.
- One f64 key: `sort_values` 2.22 to 2.25 times and `argsort` 3.61 to 3.71 times as fast as the release, `sort_values` 1.31 times as fast as a key that a user makes with CuPy.
- One f32 key with nulls: `sort_values` 2.68 to 2.78 times as fast.
- With the size limits below, no sort took over 2% longer than the release at any measured size, from 2^14 - 1 rows on.
- The same idea for `median` and `quantile` [failed a rule](#medians-and-quantiles-out-by-a-rule) that was fixed before the last session. It is not part of the claim.

## Against what a user can write today

At 2^22 rows, whole calls from Python with one RMM pool, medians. **The large factors are about the default. The last column is the gain over what a user can write, and for each call the smallest one counts.**

| call | a user writes | session | release, ms | user, ms | patch, ms | release over patch | user over patch |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `sort_values`, f64 | an integer key made with CuPy, `argsort`, `take` | first | 25.3 | 14.8 | 11.3 | 2.25 | 1.31 |
| `sort_values`, f64 | an integer key made with CuPy, `argsort`, `take` | third | 25.4 | 14.8 | 11.4 | 2.24 | 1.31 |
| two i32 keys | `sort_values` by the second key, then by the first | first | 64.5 | 19.9 | 13.8 | 4.68 | 1.44 |
| two i32 keys | `sort_values` by the second key, then by the first | third | 64.8 | 20.1 | 13.9 | 4.65 | 1.44 |
| two i32 keys | both keys in one int64 made with CuPy, `argsort`, `take` | third | 64.8 | 16.0 | 13.9 | 4.65 | 1.15 |

Two i32 keys fit in one int64 only without nulls, and the user has to know that it pays. For f64 the user needs a key like ours, with NaN and both zeros handled. We know of no shorter form that keeps the words.

**No user's form was timed for a key with nulls, or for keys of more than 64 bits together.** So the gains for those calls are gains over the default only.

## What changes

| Call | Release 26.12 | Here | From how many rows |
|---|---|---|---|
| **Several fixed-width keys** | `thrust::stable_sort` of row numbers with a comparator over the columns | One word for each key. Two neighbours of 32 bits share a word of 64. One stable radix sort for each word, the last first | 2^14 for keys of 64 bits together or less, 2^20 for longer ones |
| **One float key** | Radix sort of a pair, 8 bytes for f32 and 16 for f64 | Radix sort of one word of 4 or 8 bytes | 2^17 for f64, 2^20 for f32 |
| **One float key with nulls** | `cub::DeviceMergeSort` with a comparator | The same word. A null gets 0 or the largest word, which no float uses | 2^17 |

Below a limit the release's own code runs. It also runs for strings, decimals, small and unsigned integers, booleans, dates and durations, for a column that is a slice of another one, and for an integer key with nulls, which has no free word.

**The word of a float.** Both zeros become one word and every NaN another one above infinity. The other floats get the usual flip of the sign, or of all bits. Descending is the complement,
so equal keys stay in the order of the input. 0 and the largest word stay free.

**Where it would go in libcudf 26.12.** The change to several keys belongs to `sorted_order` for a `table_view` in `cpp/src/sort/sort_impl.cuh`, before `do_sort`. The float word replaces
`float_pair`, `float_decomposer` and `float_to_pair_fn` in `cpp/src/sort/sort_radix.cuh`, with their users `sort_radix_fn` in `sort_radix.cu` and `sorted_order_radix_fn` in `sorted_order_radix.cu`. Floats with nulls branch in
`column_sorted_order_fn` in `sort_column_impl.cuh`.
Group-by `median` and `quantile` sort by label and value through `stable_sorted_order` in `groupby_helper.cu`, so they would take the new path too. That was not measured.

## Speed

The ratio is the time of the release over the time of the patch, medians of whole calls from Python. All calls used one RMM pool.

| Session | Started, 2026-12-23, PST | Size limits |
|---|---|---|
| first | 05:51 | none: the kernels ran at every size |
| second | 06:46 | none |
| third | 11:40 | those above, **chosen after the second session** and run here as a patch would ship them |

An empty cell was not run. Where the third session is below its limit, both sides ran the release's own code and the ratio is near 1.

| case | 2^17, first | second | third | 2^20, first | second | third | 2^22, first | second | third | 2^24, first | second | third |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `sort_values`, f64 | 1.27 | 1.22 | 1.29 | 1.97 | 1.95 | 1.91 | 2.25 | 2.22 | 2.24 | 2.34 | 2.33 | 2.32 |
| `argsort`, f64 | 1.60 | 1.49 | 1.63 | 2.98 | 3.00 | 2.92 | 3.71 | 3.61 | 3.67 | 3.89 | 3.87 | 3.84 |
| `sort_values`, f32 | 1.04 | 0.99 | 1.00 | 1.19 | 1.20 | 1.14 | 1.29 | 1.27 | 1.28 | 1.30 | 1.30 | 1.30 |
| `argsort`, f32 | 1.08 | 1.00 | 0.99 | 1.43 | 1.47 | 1.39 | 1.87 | 1.82 | 1.83 | 1.94 | 1.93 | 1.90 |
| `sort_values`, f32 with 10% nulls | 1.22 | 1.18 | 1.13 | 1.56 | 1.61 | 1.52 | 2.68 | 2.68 | 2.78 | 4.51 | 4.49 | 4.34 |
| `sort_values`, f64 with 10% nulls |  |  | 1.21 |  |  |  |  |  | 2.71 |  |  |  |
| two i32 keys | 1.34 | 1.30 | 1.23 | 2.54 | 2.52 | 2.57 | 4.68 | 4.60 | 4.65 | 6.90 | 6.80 | 6.46 |
| two f32 keys | 1.35 | 1.26 | 1.24 | 1.93 | 1.93 | 1.95 | 3.22 | 3.21 | 3.28 | 5.03 | 5.04 | 4.59 |
| two i32 keys, 8 and 5 values |  | 1.53 | 1.47 |  | 2.36 | 2.36 |  | 2.88 | 2.95 |  | 3.24 | 3.28 |
| two i32 keys, sorted already |  | 1.21 | 1.22 |  | 1.58 | 1.59 |  | 1.90 | 1.95 |  | 1.99 | 2.13 |
| two i32 keys, 8 more columns |  | 1.23 | 1.28 |  | 1.87 | 1.97 |  | 2.59 | 2.65 |  | 3.44 |  |
| two i64 keys |  | 1.05 | 0.99 |  | 3.29 | 3.35 |  | 4.91 | 4.90 |  | 6.29 | 6.13 |
| two i64 keys, sorted already |  | 0.96 | 0.99 |  | 2.20 | 2.22 |  | 3.23 | 3.24 |  | 3.77 | 3.58 |
| an i32 and an f64 key |  | 0.95 | 1.00 |  | 2.72 | 2.93 |  | 4.27 | 4.28 |  | 5.72 | 5.47 |
| three i32 keys |  | 1.11 | 0.99 |  | 2.90 | 3.44 |  | 5.12 | 5.13 |  | 6.91 | 6.83 |

Input that is sorted already gains less. The runs of one cell are 7 to 101 calls of each arm in turn. In a round the first arm rotates.

The third session in milliseconds, with the middle half of the samples:

| call | rows | release, ms | middle half | patch, ms | middle half | ratio |
| --- | --- | --- | --- | --- | --- | --- |
| `sort_values`, f64 | 2^20 | 7.24 | 7.19 to 7.33 | 3.79 | 3.74 to 3.85 | 1.91 |
| `sort_values`, f64 | 2^22 | 25.4 | 25.28 to 26.41 | 11.4 | 11.28 to 12.03 | 2.24 |
| `argsort`, f64 | 2^20 | 5.26 | 5.23 to 5.29 | 1.80 | 1.77 to 1.85 | 2.92 |
| `argsort`, f64 | 2^22 | 19.2 | 19.16 to 19.21 | 5.23 | 5.21 to 5.25 | 3.67 |
| `sort_values`, f32 | 2^20 | 4.06 | 4.00 to 4.23 | 3.57 | 3.49 to 3.68 | 1.14 |
| `sort_values`, f32 | 2^22 | 11.1 | 11.06 to 11.23 | 8.66 | 8.61 to 8.75 | 1.28 |
| `argsort`, f32 | 2^20 | 1.95 | 1.93 to 1.97 | 1.40 | 1.37 to 1.43 | 1.39 |
| `argsort`, f32 | 2^22 | 5.41 | 5.40 to 5.43 | 2.96 | 2.95 to 2.99 | 1.83 |
| `sort_values`, f32 with 10% nulls | 2^20 | 5.69 | 5.48 to 5.97 | 3.75 | 3.61 to 4.06 | 1.52 |
| `sort_values`, f32 with 10% nulls | 2^22 | 25.4 | 25.07 to 25.70 | 9.15 | 9.06 to 9.67 | 2.78 |
| `sort_values`, f64 with 10% nulls | 2^22 | 35.4 | 34.95 to 35.67 | 13.1 | 13.01 to 13.37 | 2.71 |
| two i32 keys | 2^20 | 10.5 | 10.40 to 10.57 | 4.08 | 4.03 to 4.20 | 2.57 |
| two i32 keys | 2^22 | 64.8 | 64.47 to 66.18 | 13.9 | 13.82 to 14.08 | 4.65 |
| two f32 keys | 2^20 | 8.05 | 7.98 to 8.14 | 4.13 | 4.05 to 4.20 | 1.95 |
| two f32 keys | 2^22 | 45.7 | 45.60 to 45.85 | 13.9 | 13.85 to 14.16 | 3.28 |
| two i32 keys, 8 and 5 values | 2^20 | 8.89 | 8.84 to 9.00 | 3.77 | 3.68 to 3.84 | 2.36 |
| two i32 keys, 8 and 5 values | 2^22 | 32.1 | 31.97 to 32.17 | 10.9 | 10.81 to 10.96 | 2.95 |
| two i32 keys, sorted already | 2^20 | 4.85 | 4.82 to 4.90 | 3.04 | 2.98 to 3.13 | 1.59 |
| two i32 keys, sorted already | 2^22 | 14.6 | 14.47 to 14.75 | 7.46 | 7.40 to 7.53 | 1.95 |
| two i32 keys, 8 more columns | 2^20 | 12.9 | 12.82 to 13.10 | 6.55 | 6.50 to 6.62 | 1.97 |
| two i32 keys, 8 more columns | 2^22 | 83.1 | 82.87 to 83.44 | 31.3 | 31.26 to 31.37 | 2.65 |
| two i64 keys | 2^20 | 23.8 | 23.32 to 24.05 | 7.12 | 6.72 to 7.69 | 3.35 |
| two i64 keys | 2^22 | 116.1 | 116.02 to 116.25 | 23.7 | 23.67 to 23.79 | 4.90 |
| two i64 keys, sorted already | 2^20 | 11.5 | 11.42 to 11.66 | 5.20 | 5.12 to 5.46 | 2.22 |
| two i64 keys, sorted already | 2^22 | 42.9 | 42.84 to 43.04 | 13.2 | 13.21 to 13.37 | 3.24 |
| an i32 and an f64 key | 2^20 | 15.7 | 15.54 to 15.84 | 5.37 | 5.28 to 5.45 | 2.93 |
| an i32 and an f64 key | 2^22 | 84.0 | 83.89 to 84.24 | 19.6 | 19.51 to 19.73 | 4.28 |
| three i32 keys | 2^20 | 19.0 | 18.85 to 19.16 | 5.52 | 5.41 to 5.61 | 3.44 |
| three i32 keys | 2^22 | 111.5 | 111.30 to 111.81 | 21.7 | 21.67 to 21.86 | 5.13 |

### The limits

They were chosen from the first two sessions, so the third one tested them. The rule was fixed before it: no cell under 0.95 at any size. Each limit was tried with one row less, where the release must
run, and at the limit itself. The program noted which code ran, and the reader compares it with the limits.

| call | limit | one row less | at the limit |
| --- | --- | --- | --- |
| `sort_values`, f64 | 2^17 | 0.99 | 1.29 |
| `argsort`, f64 | 2^17 | 0.99 | 1.63 |
| `sort_values`, f32 | 2^20 | 1.01 | 1.14 |
| `argsort`, f32 | 2^20 | 1.00 | 1.39 |
| `sort_values`, f32 with 10% nulls | 2^17 | 0.99 | 1.13 |
| `sort_values`, f64 with 10% nulls | 2^17 | 0.99 | 1.21 |
| two i32 keys | 2^14 | 0.98 | 1.21 |
| two f32 keys | 2^14 | 1.00 | 1.17 |
| two i32 keys, 8 and 5 values | 2^14 | 1.00 | 1.22 |
| two i32 keys, sorted already | 2^14 | 1.00 | 1.16 |
| two i32 keys, 8 more columns | 2^14 | 1.00 | 1.17 |
| two i64 keys | 2^20 | 1.00 | 3.35 |
| two i64 keys, sorted already | 2^20 | 1.00 | 2.22 |
| an i32 and an f64 key | 2^20 | 1.00 | 2.93 |
| three i32 keys | 2^20 | 1.00 | 3.44 |

The smallest ratio of a sort is 0.98, one row below a limit, where both sides ran the release's own code. All 50 planted limits that were off by one row changed which code ran, and the reader saw it.

What the kernels do at small sizes without limits, second session:

| second session, no limits | 2^14 | 2^17 |
| --- | --- | --- |
| `sort_values`, f64 | 0.95 | 1.22 |
| `argsort`, f64 | 0.90 | 1.49 |
| `sort_values`, f32 | 0.89 | 0.99 |
| `argsort`, f32 | 0.83 | 1.00 |
| `sort_values`, f32 with 10% nulls | 1.10 | 1.18 |
| two i32 keys | 1.22 | 1.30 |
| two f32 keys | 1.23 | 1.26 |
| two i32 keys, 8 and 5 values | 1.34 | 1.53 |
| two i32 keys, sorted already | 1.18 | 1.21 |
| two i32 keys, 8 more columns | 1.21 | 1.23 |
| two i64 keys | 1.09 | 1.05 |
| two i64 keys, sorted already | 1.12 | 0.96 |
| an i32 and an f64 key | 1.08 | 0.95 |
| three i32 keys | 1.04 | 1.11 |

## Correctness

**Proved** in [Lean](../AsIf/Optimizations/PackedKey.lean), for a word of any width:

- `floatKey_le`: the unsigned order of the word is the order of the floats, with NaN last and equal and -0 equal to +0, for binary32 and binary64 (`fits32`, `fits64`). `intKey_le` is the same for signed integers.
- `floatKey_free` and `cell_le`: 0 and the largest word are free, also after the complement for descending, so a null sorts first or last in either direction.
- `pack_order` and `packed_chain`: words side by side sort like the tuple. One stable sort for each wide word, the last first, is the stable sort by all keys. It rests on the [chain of stable sorts](xla-sorts.md#correctness).
- `two_float_columns`: both together for two nullable columns, each with its own direction and place for nulls.
- `sort_values_eq`, in [a second file](../AsIf/Optimizations/NullableKey.lean) from an independent audit: libcudf's own comparator, written from its source, gives the same order as the words, for any number of keys, each with its own direction and place for nulls. NaN and null in one column are included.
  Four wrong variants differ, among them a NaN as the largest word (`largest_nan_differs`).
- With the keys in the wrong order it is false (`wrong_side_differs`), and so it is without the rule for zeros (`raw_zeros_differ`).

**Not proved, and only sampled:** that CUB's sort is stable, that the comparator in the proof is the one that cuDF compiles, and the Python around the kernels.

- **On the card.** Every arm of every session gave the words that NumPy computed before the run, but for the arm of a user that may lose the sign of a zero. Float inputs have NaN of both signs with many payloads, both zeros, infinities, subnormals and many ties. Each shape has one input.
- **Small columns.** The third session sorted 252 frames with 2 or 3 keys, of 1 to 40,001 rows, with the limits off, and compared them with the release itself. The second did it with 210. None differed.
- **A NaN beside a null was never sampled on a card.** All nulls in the inputs were made from NaN. An independent audit noticed it. In a copy of the kernels for the CPU it found no difference in random frames that have both, and the same copy with NaN as the largest word passes our 252 small frames, so those would not have found that error.
- **Planted defects.** On the card: the raw word of a float, zeros that keep their sign, ties in the other order, nulls on the other side, keys in the wrong order, a dropped last key. All were caught in every session that had them. The unit tests of the reader change words,
  inputs, samples, arms, routes and lines of the log, and each change must be refused.

## Medians and quantiles: out by a rule

A `median` needs one or two elements, and cuDF sorts the whole column for them. We put two calls of cuDF's own `top_k` for each quantile in place of the sort, then cuDF's own interpolation, from 2^22 rows for floats and from 2^17 for i64. Every word was right. **It is not claimed.**

| patched sorts over the selection | 2^22, second | third | 2^24, second | third | release, ms, 2^22, third | patched sorts, ms | selection, ms |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `median`, f64 | 2.27 | 2.75 | 3.98 | 3.98 | 21.4 | 7.31 | 2.65 |
| `median`, f32 | 1.88 | 1.89 | 2.75 | 2.96 | 6.36 | 4.06 | 2.15 |
| `median`, f32 with 10% nulls | 1.72 | 1.72 | 2.38 |  | 20.5 | 4.03 | 2.34 |
| `median` is a zero, f64 | 1.43 | 1.58 | 1.77 |  | 21.1 | 7.16 | 4.53 |
| `median` between two neighbours, f64 |  | 1.52 |  |  | 19.6 | 6.02 | 3.95 |
| `median`, i64 | 3.60 | 3.59 | 5.62 |  | 6.27 | 6.27 | 1.74 |
| `median`, i64 with 1024 values |  | 2.61 |  |  | 5.03 | 5.03 | 1.93 |
| three quartiles, f64 | 1.51 | 1.54 | 2.10 |  | 22.1 | 7.99 | 5.18 |
| three quartiles, all zeros, f64 |  | 0.78 |  |  | 20.9 | 7.13 | 9.11 |
| `describe`, f64 | 1.25 | 1.29 | 1.66 |  | 26.5 | 12.4 | 9.61 |

The rule, fixed before the third session, allowed no cell under 0.95, also against the patch of the sorts alone. The last case but one breaks it: a column with 60% zeros of both signs, where all three quartiles are zeros. There the selection took 9.11 ms and the patched sort 7.13.

**The cause, as far as we know it.** Both zeros are equal in the order, but they have different words, and `top_k` may return any of them. The answer has to be the zero that the sort would put at that rank. So our kernels count the zeros of the column in blocks, once for all quantiles, then fetch one block of 16,384 rows to the host for each
zero in the answer and send its word back. A median that is a zero took 4.53 ms where another one took 2.65, and three quartiles that are zeros took 9.11 ms where others took 5.18. The columns differ in more than that, for `top_k` met 10% and 60% equal values there. We did not profile it, so we do not know how much each part costs.

**What would have to change.** A guard for zeros of mixed sign: leave the call to the sort if a chosen value is a zero and the column has zeros of both signs. The guard has a price, because the selection has run by then. It was not built or measured.

The plan had one limit for all quantiles of floats, so `median` is out with them. The i64 quantiles had a limit of their own and no cell under the rule, but no gain was asked of them before the run, so we claim nothing for them.

For `median` a user is faster than our selection today, but may lose the sign of a zero:

| call | a user writes | session | release, ms | user, ms | patch, ms | release over patch | user over patch |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `median`, f64 | `top_k` and two minima, may lose the sign of a zero | second | 22.2 | 2.18 | 3.49 | 6.36 | 0.62 |
| `median`, f64 | `top_k` and two minima, may lose the sign of a zero | third | 21.4 | 1.77 | 2.65 | 8.06 | 0.67 |

The words that were expected of an interpolated quantile are those with a rounded or with a fused product. Which one cuDF gives depends on its compiler. In libcudf the change would be in `reduction::detail::quantile` in `cpp/src/reductions/quantile.cu`, and in Python in `NumericalBaseColumn.quantile`. Histograms of our own in place of `top_k` were
dropped by their rule after the first session.

### The second session was refused first

The refusal concerns a quantile. We tell it because the sorts of that session count here. The reader that was sent with the second session refused it, for one reason: the planted change `onerow` was not caught. It gives `quantile` an order of one row in place of the same row twice, and we had planted it as a
defect. By the source it is none. `quantile.cu:90` calls `select_quantile_data`, which has no short cut for one row, so index and fraction are 0 and it is the same formula on the same row (`quantiles_util.hpp:80-90` and `:147-179`). We had read the
function beside it, `select_quantile`, whose line 118 has the short cut.

After the run the reader was changed in this point only: `onerow` must give equal words. A defect took its place, `skipped`, which returns the element itself and leaves out the formula. **`skipped` never ran on a card in the second session.** It ran in the third session and was caught.
Kernels, cases, inputs, expected words, rules and times stayed as they were. The archive has the program as it was sent and its refusing output, and the reader here accepts no other reason.

## Limits

- One kind of card, a Tesla T4, and one day. Whether the three sessions had the same card is not known. The packages are those for CUDA 12.
- **Why several keys gain so much was measured in three sessions and is not explained.** Our model said 1.5 to 2.4, from cuDF's own timings of one column. We tried sorted input to tell slow reads from a slow comparator, and that test cannot decide it. So we cannot say what another card gives.
- The arms are Python around the release's own kernels. How a C++ implementation would affect dispatch costs and size thresholds remains unmeasured.
- Radix sorts need a second copy of key and row number. The memory of the arms was not measured.
- No whole program was timed. Below 2^14 rows nothing changes and nothing was measured but the row next to it.

## Repeat it

```sh
python3 -B benchmarks/cudf_sorts_evidence.py --verify docs/cudf-sorts.md   # the sessions and this page
python batch.py expect                                                     # expected words, from NumPy
python batch.py run --expect expect.json --out result.json                 # needs an NVIDIA GPU
```

`python` is Python 3.12 with the packages of `requirements.txt` in the archives, cuDF 26.12.0 for CUDA 12, and `batch.py` is [the program](../benchmarks/cudf_sorts/batch.py) of the third session in the layout of this repository, with the same syntax tree, which the reader checks. The archives hold the program of each session as it was sent, the launcher, the pinned
packages with their hashes, the expected words, the log and the samples.

## Prior work

A radix sort by the last key first is as old as punched cards. In cuDF:

- [24138](https://github.com/rapidsai/cudf/pull/24138), merged in September 2026 and part of 26.12, made the comparator for several numeric columns faster, by a factor of 1.79 over 8 columns on an RTX PRO 6000 in its own benchmark. The merge sort stayed. Our baseline has it.
- [19137](https://github.com/rapidsai/cudf/pull/19137), [19208](https://github.com/rapidsai/cudf/pull/19208) and [19227](https://github.com/rapidsai/cudf/pull/19227) brought the pair for floats in June 2025.
  [26402](https://github.com/rapidsai/cudf/pull/26402), open, removes its descending variants to save binary size and keeps the pair.
- [24214](https://github.com/rapidsai/cudf/pull/24214) gave `top_k` its selection, with one canonical key for floats. The selection that failed here used it as it is.
- [25810](https://github.com/rapidsai/cudf/pull/25810), open, sorts one string column by radix. [23101](https://github.com/rapidsai/cudf/pull/23101), open and marked as not to be merged, packs keys to sort inside lists.

We found no change, open or merged, that sorts several numeric columns by radix, or drops the pair. That is not a proof that there is none. Searched on 2026-12-23 in the issues and pull requests of cuDF, among others:
`radix sort multiple columns`, `sorted_order`, `sorted_order radix`, `faster_sort_column`, `packed keys sort`, `composite key radix`, `lexicographic radix`, `multi-column sort performance`, `float_pair`, `quantile selection`, `median top_k` and `nth_element`. We also went through the lists of changed files
of all 371 pull requests that were open at 07:55 PST that day.

## Path upstream

Small and separate, in this order:

1. **The float word**, in place of the pair. It removes code, and 26402 edits the same lines, so its author should be asked first.
2. **Floats with nulls** by the same word.
3. **Several keys** of 64 bits together or less, then longer ones from more rows on.

Each needs a build of libcudf and its own benchmarks. Contacting the authors needs the maintainer's approval. Nothing has been sent.
