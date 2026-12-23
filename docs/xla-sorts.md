# Sorting on XLA's GPU backend by radix, with the same words

[Patches](../benchmarks/xla_sorts) ·
[Proof](../AsIf/Optimizations/SortChain.lean) ·
[Checks](../benchmarks/xla_sorts/check.py) ·
[Evidence](../benchmarks/xla_sorts_evidence.py)

```python
order = jnp.lexsort((minor, major))              # a sort by two keys
table = jnp.sort(x, axis=0)                      # a sort along another dimension
slope = jax.grad(lambda x: f(jnp.sort(x)))       # a sort that carries positions
```

XLA has two sorts for NVIDIA GPUs. NVIDIA's CUB sorts by radix, in a few passes over the data. The other one is a bitonic
network of comparisons, with about `log2(n)^2 / 2` passes. XLA takes CUB only for one key, with at most one value of certain types,
along the last dimension. The three lines above miss that by one detail each, so they run on the network.

**Question.** Can XLA take the radix sort there too and return the same words?

**Result.** Yes, in both sessions on a Tesla T4. At 2^22 elements a sort by two i32 keys is 4.50 and 4.91 times as fast, the gradient
of a sort 3.82 and 3.93 times, and a sort of 8 columns along `axis=0` 24.2 and 26.0 times.

- **A user gets the same today by writing the transpose, so the claim is about the default.** This holds for the other cases as well.
  [What a user can write](#what-a-user-can-write-today) has the forms.
- **All of this is one type of card until an L4 has answered.** On an L4 the patch leaves 8 columns alone, because XLA's own table for
  that card asks for 25 or more. The gain there is none, by the rule.
- One shape got slower, `2^18 x 2`. The patch declines it now.

## The rule for each case

The patches change two passes of XLA and two functions of JAX. Each rewrite uses a sort that XLA already has.

| Case | What it becomes | When it is left alone |
|---|---|---|
| **Another dimension** | Transpose, one sort along the last dimension, transpose back | Below 2^14 elements in a column, or below 8 columns. One single column is taken above 2^14. Also wherever XLA's table for the card says network |
| **Several keys** | One stable sort of (key, permutation) for each key, the last key first, with a gather between | Below 2^17 elements, more than one dimension, not stable, or a comparator of any other form |
| **Unsigned positions**, as in JAX's gradient | The same sort: CUB's call in XLA takes them already, only the check did not | As for signed positions |
| **Rows added by a deterministic scatter** | One sort of the row numbers and a scan over whole rows, instead of over single numbers | Unless any two updates are the same row or disjoint |

A sort is also left alone when a type has no radix sort in XLA, a size is dynamic, or the extra memory reaches 2 GB, the limit that XLA
uses for `argsort`. The comparator for several keys must be `a < b or (a == b and rest)`, with both comparisons on the same two
values and with the same order of floats. A partial order is refused, because NaN has no place in it.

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

The ratio is the time of the network over the time of the radix form, medians. The first session compared two forms written in JAX
0.12.2, with CUDA 12. The second one compared **XLA main** with the output of the changed passes, with CUDA 13, in a new Colab runtime later the
same night. The card may have been the same one. An empty cell was not run. For rows the first session compared single numbers, as main sorts them
now, with whole rows.

The limits for the second session were set before it: under 2 at 2^22 elements, or under 1.5 for the gradient, a case would have been dropped.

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

**Where several keys start to pay.** Radix was forced below the limit:

| radix by force below 2^17 | 2^15 | 2^16 | 2^17 |
| --- | --- | --- | --- |
| `lexsort`, two i32 keys | 0.89 | 1.03 | 1.55 |
| `lexsort`, two f32 keys | 1.33 | 1.49 | 1.57 |
| gradient of `sort` | 1.63 | 1.64 | 2.27 |

2^16 would be near the break-even for i32 keys. The limit stays at 2^17, the smallest size that gained in every case.

**Rows, in deterministic mode.** With `--xla_gpu_deterministic_ops=true` the release 0.12.2 sorts every single number, with three operands on
the network. XLA main already splits that sort, so the honest baseline is main, and the gain is the last row of the first table. The
larger factors are what a user of the release would see:

| deterministic scatter | 2^17 | 2^20 | 2^22 | 2^24 |
| --- | --- | --- | --- | --- |
| first: release to one number at a time | 1.57 | 3.09 | 4.05 | 5.03 |
| first: release to rows | 2.84 | 8.56 | 13.6 | 18.1 |
| first: one number at a time to rows | 1.81 | 2.77 | 3.36 | 3.59 |
| second: main to changed passes | 1.82 | 2.91 | 3.66 | 3.91 |
| second: the release's form to main, both by main |  | 3.03 | 4.00 |  |

### What a user can write today

First session, all on the release:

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

**Proved** in [Lean](../AsIf/Optimizations/SortChain.lean). A list has exactly one stable sort (`StableSort.unique`). A chain of stable sorts,
the last key first, equals the stable sort by all keys, for any number of keys (`chain_eq_lexsort`, and `lexsort_eq_chain` for
permutations). With the keys in the other order it is false (`wrong_order_differs`). The transpose holds by definition
(`sortFirst_eq`), so that theorem adds nothing about XLA.

**Not proved, and only sampled:** that CUB's sort is stable, that XLA's network is, both transposes in the C++, and the C++ as a whole.
The changed passes ran here in a small driver, built from XLA's own files. It ran them over the HLO that JAX prints, and the
result was evaluated on the CPU against NumPy, with CUB's call read as a stable sort:

| check on the CPU | cases | wrong |
| --- | --- | --- |
| the driver prints what the nightly's own passes print | 124 | 0 |
| the unchanged modules give NumPy's words | 59 | 0 |
| the changed ones do, with the limits and without | 228 | 0 |
| scatters of single numbers keep main's text | 20 | 0 |
| the arms of the second session come out again | 39 | 0 |
| the arm that lost is declined now | 1 | 0 |
| the decline rules, from both sides | 95 | 0 |
| modules without sort and scatter stay the same | 90 | 0 |
| the patch for JAX gives NumPy's words | 62 | 0 |
| the same with the keys in the wrong order | 62 | 42 |
| planted defects in the C++ | 30 | all 30 seen |

- **Inputs.** Few different values, so that most keys are equal, up to 2^24 elements. Floats have NaN and both zeros. The one input for each
  shape is a sample.
- **On the card.** Every arm of both sessions gave the words that NumPy computed in advance: the known order for sorts, and one tree of additions
  for rows. Only the rows of the release and of main are free, because their order is their own.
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

- One type of card, a T4 from 2018, on Colab. The limits 2^14, 2^17 and 8 come from it.
- Nothing is known about H100, Blackwell, AMD or a TPU. The patch for JAX changes the default of `lexsort` on **every** backend, and its effect
  on a TPU was not measured. On a CPU it was not timed.
- No whole program was timed. We found no report that names several keys on a GPU at a million rows. Below about 10^5 elements nothing
  changes.
- Many short rows are another matter. [JAX issue 30296](https://github.com/jax-ml/jax/issues/30296) reports that radix made those slower on a T4.
  The patch leaves columns below 2^14 alone for that reason.
- The CUDA 12 wheels of the nightly build cannot compile CUB's sort for cards after Turing. That is as documented, and an L4 needs the
  CUDA 13 wheels.
- XLA main divides by zero on a scatter with batching dimensions if the pass runs alone. JAX cannot reach it, and the driver is the same with
  and without the patch, so the rule for those dimensions is untested.

## Repeat it

```sh
benchmarks/xla_sorts/build.sh                                            # the driver, without Bazel, under 5 minutes on 4 threads
python benchmarks/xla_sorts/check.py build/xla-sorts unpack              # the archived session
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
both sessions, the launcher, the log, the samples and the compiled HLO of every arm. A second archived session on the same card type is
[independent](retime.md) of the first.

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
4. **XLA, another dimension.** `SortRewriter` already has the tables for each card and asks in a comment for more measurements. An L4 session should come first.
5. **XLA, several keys**, for callers that do not go through `lexsort`, such as `BCOO.sort_indices`. It is the largest change to that pass, so it comes after the others.
6. **XLA, rows** in the deterministic scatter. Fewer users, and it changes the words of the release, which nothing promises.

The pass changes often, so its authors should be asked before any of the last three. Contacting them needs the maintainer's approval.
Nothing has been sent.
