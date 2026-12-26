# Radix sorting on XLA's GPU backend

[Patches](../benchmarks/xla_sorts) ·
[Proof of the chain](../AsIf/Optimizations/SortChain.lean) ·
[Proof of the keys](../AsIf/Optimizations/RadixKey.lean) ·
[Checks](../benchmarks/xla_sorts/check.py) ·
[Evidence](../benchmarks/xla_sorts_evidence.py)

```python
order = jnp.lexsort((minor, major))  # a sort by two keys
table = jnp.sort(x, axis=0)  # a sort along another dimension
slope = jax.grad(lambda x: f(jnp.sort(x)))  # a sort that carries positions
```

XLA has two sorts for NVIDIA GPUs. NVIDIA's CUB sorts by radix, in a few passes over the data. The other one is a bitonic
network of comparisons, with about `log2(n)^2 / 2` passes. XLA takes CUB only for one key, with at most one value of certain types,
along the last dimension. The three lines above miss that by one detail each, so they run on the network.

**Question.** Can XLA take the radix sort there too and return the same words?

**Result.** The tested stable sorts matched their expected output
words. The [first T4 session](../benchmarks/evidence/xla-sorts-release-t4.tar.gz)
compared JAX expressions on the release. The [second T4 session](../benchmarks/evidence/xla-sorts-main-t4.tar.gz)
and the [L4 session](../benchmarks/evidence/xla-sorts-main-l4.tar.gz)
compared HLO from main and from the changed passes. The two T4
ratios therefore have different baselines. The archived patches
still have [compilation and wrong-result cases](#limits).

- **T4, 2^22 elements:** a sort by two i32 keys is 4.50 and 4.91 times as fast, the gradient of a sort 3.82 and 3.93 times, and a sort of 8 columns along
  `axis=0` 24.2 and 26.0 times.
- **L4, 2^22 elements:** two i32 keys are 4.12 times as fast and the gradient 3.19 times. The patch leaves 8 columns alone there, because XLA's own table for
  that card asks for 25 or more. With 25 or 64 columns of 2^18, or 25 columns of 2^20, an i32 sort along `axis=0` was 27.8 to 92.9 times as fast.
- Users can [transpose by hand or chain stable sorts](#what-a-user-can-write-today).
  Packing both keys into one word can be faster still.
  On the L4 the transpose by hand also gains where the patch
  [leaves a shape alone](#nvidia-l4-one-session).
- **The L4 result is one session on one card, without confirmation.** Nothing that the patch changes was slower than main in it.
- On the T4 one shape got slower, `2^18 x 2`. The patch declines it now.

## The rule for each case

The patches change two passes of XLA and two functions of JAX. Each rewrite uses a sort that XLA already has.

| Case | What it becomes | When it is left alone |
|---|---|---|
| **Another dimension** | Transpose, one sort along the last dimension, transpose back | Below 2^14 elements in a column, or below 8 columns. One single column is taken above 2^14. Also wherever XLA's table for the card says network |
| **Several keys** | One stable sort of (key, permutation) for each key, the last key first, with a gather between | Below 2^17 elements, more than one dimension, not stable, or a comparator of any other form |
| **Unsigned positions**, as in JAX's gradient | The same sort: CUB's call in XLA takes them already, only the check did not | As for signed positions. For keys of 32 bits XLA wants more than 2^14 elements on a T4 and more than 2^15 on an L4 |
| **Rows added by a deterministic scatter** | One sort of the row numbers and a scan over whole rows, instead of over single numbers | Unless any two updates are the same row or disjoint |

A sort is also left alone when a type has no radix sort in XLA, a size is dynamic, or the extra memory reaches 2 GB, the limit that XLA
uses for `argsort`. The comparator for several keys must be `a < b or (a == b and rest)`, with both comparisons on the same two
values and with the same order of floats. For several keys a partial order is refused, because NaN has no place in it.

The limit of 2 GB is not exact. A single column along dimension 0 skips that test, so 2^29 numbers of 32 bits are taken, and the compiler plans slightly more than 2 GiB for them. For several keys the values that are gathered afterwards are not counted.
**One key along another dimension is taken in two cases where XLA promises no order**: ties of an unstable sort, and NaN with a partial order. Main does the same along the last dimension. "The same words" does not cover those two.

**Why 8 columns.** CUB gives each long column to one thread block. With two columns most of the card waits, so the time follows the length
of a column and not the amount of data. The network costs about 0.82 ms for each column of 2^18, and radix about 1.9 ms for two
columns or a few. By this model the break-even is between 2 and 3 columns for i32 keys, and higher with positions. Measured are 2, which
lose, and 8, which gain. 3 to 7 are open, so they are left alone. XLA has a table of its own for newer cards, which asks for more columns
anyway. The real pass acts for:

| `axis=0`, i32, rows: | 2^13 | 2^14 | 2^16 | 2^18 | 2^20 | 2^22 |
| --- | --- | --- | --- | --- | --- | --- |
| T4, columns from 1 to 256 that change | none | 8 to 256 | 1, 8 to 256 | 1, 8 to 256 | 1, 8 to 255 | 1, 8 to 63 |
| L4, columns from 1 to 256 that change | none | 53 to 256 | 1, 37 to 256 | 1, 25 to 256 | 1, 25 to 255 | 1, 25 to 63 |

## Speed

Each ratio divides the median baseline time by the median candidate
time. Main uses the network in every case but the rows. There it
sorts single numbers by radix. The changed form sorts whole rows, by radix from 2^22 elements on and on the network below. An empty cell was not run.

The limits for the sessions with XLA main were set before them: under 2 at 2^22 elements, or under 1.5 for the gradient, a case would have
been dropped. None was, on either card.

### Tesla T4, two sessions

The first session compared two forms written in JAX 0.12.2, with CUDA 12. The second one compared **XLA main** with the output of the changed
passes, with CUDA 13, in a new Colab runtime later the same night. The card may have been the same one. For rows the first session compared single
numbers, as main sorts them now, with whole rows.

| case | 2^17, first | second | 2^20, first | second | 2^22, first | second | 2^24, first | second |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `lexsort`, two i32 keys | 1.44 | 1.55 | 3.77 | 4.75 | 4.50 | 4.91 | 5.80 | 6.19 |
| `lexsort`, two f32 keys | 1.54 | 1.57 | 3.36 | 3.61 | 3.93 | 4.02 | 5.11 | 5.08 |
| `lexsort`, three i32 keys | 1.40 |  | 3.62 | 3.98 | 4.29 | 4.69 | 5.39 |  |
| `BCOO.sort_indices` | 1.38 |  | 2.52 | 2.71 | 2.87 | 3.06 | 3.54 |  |
| gradient of `sort` | 2.21 | 2.27 | 4.10 | 4.53 | 3.82 | 3.93 | 4.65 | 4.69 |
| `sort(axis=0)`, 8 columns | 1.15 | 1.54 | 12.0 | 14.3 | 24.2 | 26.0 | 36.0 | 40.2 |
| rows of 64 f32 | 1.81 | 1.82 | 2.77 | 2.91 | 3.36 | 3.66 | 3.59 | 3.91 |

Three ratios differ by more than 15% between the sessions: two i32 keys at 2^20 and the 8 columns at 2^17 and 2^20. All three are larger in
the second one.

The second session in milliseconds, with the middle half of the samples. At 2^20 the samples of several cases fall into two groups, for
both arms. We do not know why. At 2^22 they do not.

| case | elements | main, ms | middle half | changed, ms | middle half | ratio |
| --- | --- | --- | --- | --- | --- | --- |
| `lexsort`, two i32 keys | 2^20 | 8.917 | 5.72 to 8.94 | 1.876 | 1.45 to 1.90 | 4.75 |
| `lexsort`, two i32 keys | 2^22 | 28.3 | 28.28 to 28.41 | 5.773 | 5.73 to 5.80 | 4.91 |
| `lexsort`, two f32 keys | 2^20 | 9.532 | 5.94 to 9.56 | 2.643 | 1.78 to 2.66 | 3.61 |
| `lexsort`, two f32 keys | 2^22 | 29.6 | 29.52 to 29.58 | 7.345 | 7.34 to 7.37 | 4.02 |
| `lexsort`, three i32 keys | 2^20 | 8.394 | 8.35 to 11.16 | 2.107 | 2.09 to 2.56 | 3.98 |
| `lexsort`, three i32 keys | 2^22 | 43.8 | 43.74 to 43.89 | 9.341 | 9.33 to 9.38 | 4.69 |
| `BCOO.sort_indices` | 2^20 | 6.134 | 6.10 to 6.15 | 2.261 | 2.24 to 2.28 | 2.71 |
| `BCOO.sort_indices` | 2^22 | 31.7 | 31.62 to 32.04 | 10.4 | 10.29 to 10.46 | 3.06 |
| gradient of `sort` | 2^20 | 9.310 | 6.07 to 9.35 | 2.056 | 1.57 to 2.13 | 4.53 |
| gradient of `sort` | 2^22 | 31.0 | 30.94 to 31.10 | 7.888 | 7.86 to 7.95 | 3.93 |
| `sort(axis=0)`, 8 columns | 2^20 | 20.7 | 20.64 to 20.86 | 1.445 | 1.38 to 1.58 | 14.3 |
| `sort(axis=0)`, 8 columns | 2^22 | 132.7 | 132.24 to 133.13 | 5.113 | 5.09 to 5.16 | 26.0 |
| rows of 64 f32 | 2^20 | 1.825 | 1.80 to 2.39 | 0.627 | 0.61 to 0.87 | 2.91 |
| rows of 64 f32 | 2^22 | 6.098 | 6.06 to 6.17 | 1.665 | 1.64 to 1.69 | 3.66 |

**Other shapes along `axis=0`.** "By hand" is the transpose that a user writes. The rows below 2^14 elements were forced. The
patch and the transpose by hand take the same time.

| `axis=0` | shape | main, ms | radix, ms | by hand, ms | ratio | the patch now |
| --- | --- | --- | --- | --- | --- | --- |
| `sort` i32 | 2^12 x 8 | 0.201 | 0.158 | 0.160 | 1.27 | declined |
| `sort` i32 | 2^13 x 8 | 0.291 | 0.251 | 0.242 | 1.16 | declined |
| `sort` i32 | 2^14 x 8 | 0.840 | 0.546 | 0.540 | 1.54 | changed |
| `sort` i32 | 2^17 x 8 | 20.7 | 1.445 | 1.442 | 14.3 | changed |
| `sort` i32 | 2^19 x 8 | 132.7 | 5.113 | 5.090 | 26.0 | changed |
| `sort` i32 | 2^21 x 8 | 768.7 | 19.1 | 18.7 | 40.2 | changed |
| `sort` i32 | 2^20 x 1 | 3.862 | 0.497 | 0.491 | 7.78 | changed |
| `sort` i32 | 2^18 x 2 | 1.645 | 1.895 | 1.900 | 0.87 | declined |
| `sort` i32 | 2^18 x 32 | 419.8 | 4.199 | 4.164 | 100.0 | changed |
| `sort` i32 | 2^14 x 64 | 3.140 | 0.654 | 0.650 | 4.80 | changed |
| `sort` i32 | 2^14 x 512 | 35.3 | 4.275 | 4.263 | 8.25 | changed |
| `argsort` f32 | 2^17 x 8 | 20.7 | 2.640 | 2.631 | 7.84 | changed |
| `argsort` f32 | 2^19 x 8 | 129.8 | 10.8 | 10.7 | 12.0 | changed |

### NVIDIA L4, one session

The same programs, inputs and nightly build as in the second session, with the HLO that the changed passes write for this card. To XLA the L4 is an Ampere card
(compute capability 8.9), so it gets the table that was made on an A100.

| L4, main to changed passes | 2^17 | 2^18 | 2^20 | 2^22 | 2^24 |
| --- | --- | --- | --- | --- | --- |
| `lexsort`, two i32 keys | 1.46 | 2.19 | 4.00 | 4.12 | 8.47 |
| `lexsort`, two f32 keys | 1.47 |  | 3.21 | 2.52 | 5.46 |
| `lexsort`, three i32 keys |  |  | 4.00 | 9.38 |  |
| `BCOO.sort_indices` |  |  | 3.42 | 3.26 |  |
| gradient of `sort` | 1.66 |  | 3.70 | 3.19 | 6.69 |
| rows of 64 f32 | 1.31 |  | 1.74 | 4.11 | 3.43 |

The smallest gain is 1.31 times, for rows at 2^17. In milliseconds, with the middle half of the samples:

| case | elements | main, ms | middle half | changed, ms | middle half | ratio |
| --- | --- | --- | --- | --- | --- | --- |
| `lexsort`, two i32 keys | 2^20 | 1.634 | 1.62 to 1.66 | 0.409 | 0.40 to 0.42 | 4.00 |
| `lexsort`, two i32 keys | 2^22 | 10.0 | 10.01 to 10.12 | 2.440 | 2.40 to 2.48 | 4.12 |
| `lexsort`, two f32 keys | 2^20 | 1.835 | 1.82 to 1.85 | 0.572 | 0.57 to 0.59 | 3.21 |
| `lexsort`, two f32 keys | 2^22 | 11.2 | 11.10 to 11.26 | 4.435 | 4.41 to 4.47 | 2.52 |
| `lexsort`, three i32 keys | 2^20 | 2.129 | 2.12 to 2.15 | 0.532 | 0.52 to 0.55 | 4.00 |
| `lexsort`, three i32 keys | 2^22 | 34.2 | 34.12 to 34.21 | 3.645 | 3.62 to 3.66 | 9.38 |
| `BCOO.sort_indices` | 2^20 | 1.672 | 1.66 to 1.70 | 0.490 | 0.48 to 0.50 | 3.42 |
| `BCOO.sort_indices` | 2^22 | 12.0 | 11.85 to 12.03 | 3.670 | 3.58 to 3.71 | 3.26 |
| gradient of `sort` | 2^20 | 1.640 | 1.64 to 1.65 | 0.443 | 0.43 to 0.45 | 3.70 |
| gradient of `sort` | 2^22 | 9.170 | 9.11 to 9.28 | 2.870 | 2.85 to 2.90 | 3.19 |
| rows of 64 f32 | 2^20 | 0.554 | 0.54 to 0.57 | 0.318 | 0.30 to 0.36 | 1.74 |
| rows of 64 f32 | 2^22 | 3.182 | 3.17 to 3.21 | 0.774 | 0.76 to 0.79 | 4.11 |

**Along `axis=0`** the patch changes the first nine shapes. For the last ten XLA's table says network, and radix was forced to see what that costs:

| `axis=0`, L4 | shape | main, ms | radix, ms | by hand, ms | main / radix | main / by hand | by hand / radix | the patch |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `sort` i32 | 2^20 x 1 | 1.112 | 0.233 | 0.229 | 4.77 | 4.86 | 0.98 | changed |
| `sort` i32 | 2^14 x 53 | 0.956 | 0.258 | 0.254 | 3.71 | 3.76 | 0.99 | changed |
| `sort` i32 | 2^14 x 128 | 2.002 | 0.427 | 0.426 | 4.68 | 4.70 | 1.00 | changed |
| `sort` i32 | 2^16 x 37 | 4.503 | 0.547 | 0.551 | 8.24 | 8.17 | 1.01 | changed |
| `sort` i32 | 2^16 x 64 | 7.637 | 0.944 | 0.981 | 8.09 | 7.79 | 1.04 | changed |
| `sort` i32 | 2^18 x 25 | 61.7 | 2.219 | 2.216 | 27.8 | 27.9 | 1.00 | changed |
| `sort` i32 | 2^18 x 64 | 342.6 | 6.234 | 6.265 | 55.0 | 54.7 | 1.00 | changed |
| `sort` i32 | 2^20 x 25 | 953.5 | 10.3 | 10.3 | 92.9 | 92.6 | 1.00 | changed |
| `argsort` f32 | 2^18 x 25 | 58.2 | 5.773 | 5.769 | 10.1 | 10.1 | 1.00 | changed |
| `sort` i32 | 2^14 x 8 | 0.287 | 0.222 | 0.198 | 1.29 | 1.44 | 0.89 | left alone |
| `sort` i32 | 2^17 x 8 | 2.287 | 0.808 | 0.784 | 2.83 | 2.92 | 0.97 | left alone |
| `sort` i32 | 2^19 x 8 | 13.0 | 3.223 | 3.731 | 4.03 | 3.48 | 1.16 | left alone |
| `sort` i32 | 2^21 x 8 | 405.0 | 13.2 | 52.9 | 30.8 | 7.66 | 4.02 | left alone |
| `sort` i32 | 2^14 x 39 | 0.765 | 0.252 | 0.375 | 3.03 | 2.04 | 1.49 | left alone |
| `sort` i32 | 2^14 x 52 | 0.957 | 0.266 | 0.449 | 3.60 | 2.13 | 1.69 | left alone |
| `sort` i32 | 2^16 x 36 | 4.345 | 0.546 | 1.217 | 7.95 | 3.57 | 2.23 | left alone |
| `sort` i32 | 2^18 x 16 | 13.9 | 1.802 | 3.283 | 7.69 | 4.22 | 1.82 | left alone |
| `sort` i32 | 2^18 x 24 | 47.0 | 2.175 | 6.137 | 21.6 | 7.66 | 2.82 | left alone |
| `argsort` f32 | 2^19 x 8 | 12.8 | 7.252 | 3.657 | 1.77 | 3.51 | 0.50 | left alone |

- **Where the table says radix, the patch and a transpose by hand take the same time**, within 4%.
- **Where it says network, a user's own transpose is faster than the patch.** The patch leaves these shapes as main has them. The transpose by hand
  goes through the same table and stays on the network, but sorts along the last dimension. That alone was 1.44 to 7.66 times as fast as main.
- **A finding for XLA, not part of the patch: for an L4 this table is too careful at six of the ten shapes, about even at three and right at one.** It
  decides about the transposed sort, so the fair measure is `by hand / radix`. At the six, radix was 1.49 to 4.02 times as fast as the transposed network. At the
  three the two were within 16%, `2^14 x 8`, `2^17 x 8` and `2^19 x 8`. At the last one radix lost, `argsort` of `2^19 x 8`, with 0.50. Against main, which does not transpose, radix was
  faster at all ten, 1.29 to 30.8 times. The report of the archived program makes only that second comparison and calls all ten too careful.
- **A prediction failed.** Said before the run: at `2^19 x 8` radix by force has a ratio of 12, between 6 and 24. It was 4.03. We had expected
  the network to gain a factor of 2 to 4 over the T4. It took 13.0 ms instead of 132.7, about ten times faster, and radix 3.223 instead of 5.113.
  At `2^21 x 8` the network needs 405.0 ms for four times the data. A larger cache could explain both. We did not check.

### Where several keys start to pay

"By force" marks a size that the patch leaves alone:

| network to radix | card | 2^15 | 2^16 | 2^17 | 2^18 |
| --- | --- | --- | --- | --- | --- |
| `lexsort`, two i32 keys | T4 | 0.89, by force | 1.03, by force | 1.55 | 2.74 |
| `lexsort`, two i32 keys | L4 | 1.14, by force | 1.28, by force | 1.46 | 2.19 |
| `lexsort`, two f32 keys | T4 | 1.33, by force | 1.49, by force | 1.57 |  |
| `lexsort`, two f32 keys | L4 | 1.37, by force | 1.37, by force | 1.47 |  |
| gradient of `sort` | T4 | 1.63 | 1.64 | 2.27 |  |
| gradient of `sort` | L4 | 1.40, by force | 1.51 | 1.66 |  |

The limit for several keys is 2^17, the smallest size that gained in every case on the T4. There 2^16 would be near the break-even for i32 keys. On the L4
radix was ahead from 2^15 on, so the limit is careful there. The gradient has one key and follows XLA's own limit, which is lower.

### Rows, in deterministic mode

With `--xla_gpu_deterministic_ops=true` the release 0.12.2 sorts every single number, with three operands on
the network. XLA main already splits that sort, so the honest baseline is main, and the gain is in the rows "main to changed passes". The
larger factors are what a user of the release would see:

| deterministic scatter | 2^17 | 2^20 | 2^22 | 2^24 |
| --- | --- | --- | --- | --- |
| first: release to one number at a time | 1.57 | 3.09 | 4.05 | 5.03 |
| first: release to rows | 2.84 | 8.56 | 13.6 | 18.1 |
| first: one number at a time to rows | 1.81 | 2.77 | 3.36 | 3.59 |
| second: main to changed passes | 1.82 | 2.91 | 3.66 | 3.91 |
| second: the release's form to main, both by main |  | 3.03 | 4.00 |  |
| L4: main to changed passes | 1.31 | 1.74 | 4.11 | 3.43 |
| L4: the release's form to main, both by main |  | 2.77 | 2.86 |  |

### What a user can write today

First session, on the T4 and all on the release:

| case | a user writes | 2^17 | 2^20 | 2^22 | 2^24 |
| --- | --- | --- | --- | --- | --- |
| two i32 keys | `lexsort(batch_size=1)` | 1.34 | 3.29 | 4.02 | 5.17 |
| two i32 keys, 25 bits in all | one packed u32 key | 2.26 | 5.98 | 8.97 | 12.3 |
| two i32 keys, full range | one packed u64 key | 1.63 | 3.42 | 5.23 | 7.37 |
| `BCOO.sort_indices` | one flat u32 key | 2.04 | 3.88 | 4.25 | 5.22 |
| gradient of `sort` | gradient of `x[argsort(x)]` | 2.17 | 3.77 | 3.17 | 3.76 |
| `sort(axis=0)`, 8 columns | transpose, sort, transpose | 1.15 | 12.0 | 24.2 | 36.0 |

**Packed keys are faster than the patch**, because they need one sort instead of two. They need keys of 32 bits in all, or JAX's 64-bit types,
which are off by default. A pass could pack two keys by itself. This one does not.

## Memory

Radix needs a second copy, and the network does not. Compiled for a T4, without running:

| temporary bytes for each element, 2^22 | main | changed |
| --- | --- | --- |
| `lexsort`, two i32 keys | 8 | 20 |
| `lexsort`, two f32 keys | 8 | 36 |
| `lexsort`, three i32 keys | 12 | 24 |
| `BCOO.sort_indices` | 20 | 24 |
| gradient of `sort` | 8 | 36 |
| `sort(axis=0)`, 8 columns | 4 | 12 |

A float sort along another dimension has two limits of 2 GB, one for the transposed copies and one for the packed floats. So it can take about
twice that before it is declined.

## Correctness

The [proof](../AsIf/Optimizations/SortChain.lean) starts from distinct
row identities and requires each key order to be transitive and total.
Many rows may share the same key. The stable result is unique
(`StableSort.unique`). A chain of stable sorts,
the last key first, equals the stable sort by all keys, for any number of keys (`chain_eq_lexsort`, and `lexsort_eq_chain` for
permutations). With the keys in the other order it is false (`wrong_order_differs`). The transpose holds by definition
(`sortFirst_eq`), so that theorem adds nothing about XLA.
[RadixKey.lean](../AsIf/Optimizations/RadixKey.lean), from an independent audit, adds the keys: `radix_chain` says that one stable sort by CUB's word for each key, the last first, is the stable sort by the
comparator that the patch accepts, for any number of keys, each with its own type and direction. `cub_zeros_differ` shows why XLA must not hand a float key to CUB as a float: CUB sorts -0 as +0.

**Not proved, and only sampled:** that CUB's sort is stable, that XLA's network is, both transposes in the C++, and the C++ as a whole.
The changed passes ran here in a small driver, built from XLA's own files. It ran them over the HLO that JAX prints, and the
result was evaluated on the CPU against NumPy, with CUB's call read as a stable sort. The arms of both cards were made before the rule for 8 columns,
so the check makes them again with the final passes:

| check on the CPU | cases | wrong |
| --- | --- | --- |
| the driver prints what the nightly's own passes print | 124 | 0 |
| the unchanged modules give NumPy's words | 59 | 0 |
| the changed ones do, with the limits and without | 228 | 0 |
| scatters of single numbers keep main's text | 20 | 0 |
| the arms timed on the T4 and the L4 come out again | 85 | 0 |
| the arm that lost is declined now | 1 | 0 |
| the decline rules, from both sides | 95 | 0 |
| modules without sort and scatter stay the same | 90 | 0 |
| the patch for JAX gives NumPy's words | 62 | 0 |
| the same with the keys in the wrong order | 62 | 42 |
| planted defects in the C++ | 30 | all 30 seen |

- **Inputs.** Few different values, so that most keys are equal, up to 2^24 elements. Floats have NaN and both zeros. The one input for each
  shape is a sample.
- **On the cards.** The [reader](../benchmarks/xla_sorts_evidence.py)
  compares output hashes to the expected sort order or addition tree
  only for arms with a specified order. For example, at 2^22 elements
  the release scatter output hash starts with `db7f340c706222`. The
  stable row version starts with `7f60da16173381`. Main happened to
  match the latter on both cards.
- **Zeros and NaN.** Each key keeps its own comparison, with JAX's rules: -0 equals +0, all NaN are equal and last.
- **Rows keep the words of the form with a stable sort**, one number at a time. They do **not** keep those of release 0.12.2, whose
  sort moves equal keys in an order that nothing defines. XLA main sorts without asking for stability too. The patch asks for it.
- **A gap in the first version.** The pass made instructions before it knew that every key can be sorted, so a declined module had other
  numbers in its names. The check of the serialized bytes showed it.
- **XLA's own test programs were not run.** They need MLIR or a GPU. The patches add tests to them, which were only type-checked. The HLO in
  those files went through both builds of the driver. One old test expects something else, `NoRewriteNonMinorSortDimension`.
  It pins this gap, and the patch turns it round. Two tests of the scatter pin the form for single numbers on whole rows, so the patch gives them a
  part of a row. That run is not archived. The size limits for a card without a table have no test there.
  The decline check covers them.

## Limits

- **The patches as archived have two bugs.** An independent audit found them after the sessions.
  First, a stable sort of a single array of at least 2^17 elements, whose comparator compares that array more
  than once, no longer compiles: XLA stops with `RET_CHECK` in `hlo_computation.cc`. The new code always returns a tuple, and such a sort returns an array. We know no JAX call that makes one.
  The repair is to return `results[0]` if the sort has one operand. It is not in the patch here, which stays the one that the sessions ran, and nobody has built it yet. Do not
  take the part for several keys upstream without it and a test for it.
- **Second, the rows of a deterministic scatter with `multiply` in a table of 2^32 numbers or more.** XLA pads the shifted row numbers with the number of elements, in the type of the row numbers. For S32 that wraps to
  rows x columns modulo 2^32, read as a signed number. The patch works on row numbers, so if the result is the number of a real row, that whole row can become zero: row 0 for 1,048,576 x 4,096, and row 4,096 for
  1,048,577 x 4,096. **The patch makes this worse than main**, which loses at most one number of the table, and in the second example none. `add`, which JAX uses for `.at[].add`, can only change the sign of a zero.
  Padding with the number of rows or with -1 should repair it. Nobody has built that. The audit found this in the module that the patched compiler writes, evaluated on a CPU, not on a card.
- **On such tables main itself is wrong in another way, and the patch is right.** An `add` to rows 5 and 1,048,581 of an `f16` table of 2,097,152 x 4,096 gives row 5 the sum of both, because main numbers single elements in S32 and they collide.
- **A deterministic scatter with a floating-point `subtract` and repeated rows gives wrong values in main, and the patches do not repair that.** For updates of whole rows the patches often give another wrong value than main, because their sort is stable and main's is not. On XLA's CPU backend with this pass, 13 updates [i, i] for i = 1 to 13 to one row of 100 give 101 and 95 in main, 99 and 99 with the patches, and 9 and 9 is right. So main even gives two columns with equal updates different values. Updates of 1, 2 and 4 to one row of 100 give 99 instead of 93, because the pass combines the updates among
  themselves with `subtract`, which is not associative. JAX's `x.at[i].subtract(u)` with repeated indices gives such a module. The audit lowered it with JAX 0.12.3.dev20261222 for the CPU and evaluated it there: 93 as
  written, and 99 after the pass, with and without the patch. `add` and `multiply` stayed right. The whole GPU pipeline and a real card were not run. The pass is off unless deterministic operations are asked for.
  [XLA issue 47330](https://github.com/openxla/xla/issues/47330) reports 231 modules that change after this pass and names no cause. We have not checked whether this is one of them.
- Two types of card, both on Colab: a T4 from 2018 in two sessions, and an L4 in one. Ratios between two sessions on the T4 moved by more than 15%
  in places, so a ratio near 1 on the L4 needs a second session.
- The limits 2^14, 2^17 and 8 come from the T4. On the L4 no shape between 1 and 8 columns was run.
- Nothing is known about A100, H100, Blackwell, AMD or a TPU. That XLA gives an L4 the table of the A100 does not make the two alike. The patch for JAX changes the default of `lexsort` on **every** backend, and its effect
  on a TPU was not measured. On a CPU it was not timed.
- No whole program was timed. We found no report that names several keys on a GPU at a million rows. Below 2^17 elements
  several keys and several columns stay as they are.
- Many short rows are another matter. [JAX issue 30296](https://github.com/jax-ml/jax/issues/30296) reports that radix made those slower on a T4.
  The patch leaves columns below 2^14 alone for that reason.
- The CUDA 12 wheels of the nightly build cannot compile CUB's sort for cards after Turing. That is as documented. The L4 session
  used the CUDA 13 wheels.
- XLA main divides by zero on a scatter with batching dimensions if the pass runs alone. JAX cannot reach it, and the driver is the same with
  and without the patch, so the rule for those dimensions is untested.

## Repeat it

```sh
benchmarks/xla_sorts/build.sh                                            # the driver, without Bazel, under 5 minutes on 4 threads
python benchmarks/xla_sorts/check.py build/xla-sorts unpack              # the archived sessions
python benchmarks/xla_sorts/inputs.py build/xla-sorts                    # the HLO that the passes get
python benchmarks/xla_sorts/inputs.py build/xla-sorts rows
python benchmarks/xla_sorts/inputs.py build/xla-sorts rowsD1
python benchmarks/xla_sorts/check.py build/xla-sorts run record.json.gz
python3 -B benchmarks/xla_sorts_evidence.py --verify docs/xla-sorts.md   # the sessions, the record and this page
```

`python` is Python 3.12 with the packages of `build/xla-sorts/session/requirements.txt`, the nightly build of JAX that the second session used. No GPU is needed.
The nightly wheels may leave their index. The driver has XLA's own versions of Abseil, protobuf and RE2.

| Patch | Applies to |
|---|---|
| [xla-sort-rewriter.patch](../benchmarks/xla_sorts/xla-sort-rewriter.patch) | XLA `c5670eb1f4df71092553a4c18d6e8542aae7c96b` |
| [xla-scatter-rows.patch](../benchmarks/xla_sorts/xla-scatter-rows.patch) | The same |
| [jax-sort.patch](../benchmarks/xla_sorts/jax-sort.patch) | JAX `624c06409935f3546c1ecd415eebfb2329bb94d5` |

The nightly build is from XLA `1f4964ed5e`, where the two passes have the same source as at that commit. The archives hold the programs of
the three sessions, the launchers, the logs, the samples and the compiled HLO of every arm. A second archived session on the same card type is
[independent](retime.md) of the first. The L4 has only one.

## Prior work

A radix sort by the last key first is as old as punched cards, and `numpy.lexsort` documents the same order. In these projects:

- [JAX 41186](https://github.com/jax-ml/jax/pull/41186), merged in October 2026, gave `lexsort` a `batch_size` with 16 as the default, to compile faster. With 1 it
  is the chain above. Its author could not measure a GPU and offered to change the default.
- [XLA 55860](https://github.com/openxla/xla/pull/55860), merged in December 2026, splits the sort inside the deterministic scatter so that radix can take it. It keeps single numbers.
- [XLA 13110](https://github.com/openxla/xla/pull/13110) allowed batches of rows, only along the last dimension.
  [XLA 36043](https://github.com/openxla/xla/pull/36043) added `argsort` of floats, with signed positions only.
- NVIDIA describes the radix sort itself in [Onesweep](https://arxiv.org/abs/2206.01784).

We found no change, open or merged, for another dimension or for unsigned positions. That is not a proof that there is none. Searched on
2026-12-22 and 2026-12-23 in the issues and pull requests of XLA and JAX: `SortRewriter`, `SortRewriter operands`, `SortRewriter U32 value numpy order`,
`bitonic`, `radix sort multi operand`, `LSD radix sort gather`, `sort multiple keys gpu`, `sort CUB`, `numpy order argsort U32`,
`sort uint32 values bitonic fallback`, `lexsort`, `sort jvp index dtype`, `_sort_jvp`, `int_dtype_for_shape`, `unsigned index sort gradient`,
`grad sort slow gpu`, `median quantile gradient slow`, `unique axis=0 gpu slow`, `sort dimension`, `transposed`, `minor`, `segmented`, `GpuLayoutAssignment sort`,
`MoveDimToMinor`, `scatter determinism expander`, `ScatterDeterminismExpander scan`, `deterministic scatter slow` and
`segmented scan deterministic scatter rows`. Of the XLA pull requests merged since June 2026 with "sort" in the title, 45 of 78 were read, the rest
judged by title.

## Path upstream

Small and separate, in this order. Each one stands alone:

1. **JAX, the gradient.** Signed positions in `_sort_jvp`, a few lines. No new code path.
2. **JAX, `lexsort`.** One key for each sort from 2^17 elements on. This answers the open offer of 41186, and needs a word from its author on TPUs.
3. **XLA, unsigned positions** in `SortRewriter`, two lines. With this the first one is not needed, and other callers gain too.
4. **XLA, another dimension.** `SortRewriter` already has the tables for each card and asks in a comment for more measurements.
   The [table for an L4](#nvidia-l4-one-session) is a separate question, and needs more than one session.
5. **XLA, several keys**, for callers that do not go through `lexsort`, such as `BCOO.sort_indices`. It is the largest change to that pass, so it comes after the others.
6. **XLA, rows** in the deterministic scatter. Fewer users, and it changes the words of the release, which nothing promises.

The pass changes often, so its authors should be asked before any of the last three. Contacting them needs the maintainer's approval.
Nothing has been sent.
