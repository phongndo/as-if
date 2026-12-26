# Floating-point sums of integers

[Pass](../llvm/ExactReduce.cpp) ·
[Proof](../AsIf/Optimizations/ExactReduce.lean) ·
[Tests](../tests/kernels/exact_reduce.py) ·
[Refinement queries](../tests/llvm/exact_refine.py) ·
[Plans](../benchmarks/exact-reduce-plan.md), [second](../benchmarks/exact-reduce-v2-plan.md),
[third](../benchmarks/exact-reduce-v3-plan.md)

```c
float s = 0;
for (i = 0; i < n; i++) { float d = a[i] - b[i]; s += d * d; }   // int8_t a, b
```

A compiler may not reorder this loop, because floating-point addition is not
associative. LLVM and GCC therefore add in order, one element at a time. But every
term here is an integer. While the total stays at or below 2^24, no addition rounds,
and the order cannot be seen in the result. `ExactReduce` runs such loops on integer
accumulators in chunks, with a test for each chunk. No source change, fast-math flag
or annotation is needed.

On one Ryzen 9 9950X core, unmodified [sqlite-vec](https://github.com/asg017/sqlite-vec)
queries over int8 vectors run **3.2 to 6.8 times** as fast as GCC's build and 4.5 to
10.5 times as fast as Clang's, with equal results. Loops of 8 or 16 iterations lose up
to 29%. Hand-written VNNI code without the test is 2.0 to 2.6 times as fast as the pass.
The pass is a research plugin, not a supported one.

## Contract

A format with precision `p` holds every integer up to `2^p` in magnitude.
Start with an exact integer `S` in this range, using +0 for zero. Each
term must represent an integer exactly. Under nearest-even rounding the
[condition `Within`](../AsIf/Optimizations/ExactReduce.lean) bounds the
**absolute value of every partial sum**, including the initial and final
values, by `2^p`. The pass uses two sufficient tests. `M` bounds the
magnitude of each term.

| Test | Condition | For |
|---|---|---|
| Before the chunk | `\|S\| + K * M <= 2^p`, with `K` terms of at most `M` | any signs |
| After the chunk | `S + chunk <= 2^p` | terms that are never negative |

Either one keeps every partial sum within `2^p`, so each addition is exact and the
result equals the converted integer sum. Lean proves this for any format that holds
its integers up to `2^p`, and instantiates binary32 and binary64:

- `exact`, `before`, `after`: an admitted chunk returns the serial result.
- `fused`: the same for one fused multiply-add per term.
- `resume`: a refused chunk may continue the original loop from its first element.
- `order`, `lanes`: the integers may be added in any order, and 32-bit lanes that
  wrap between steps still end at the right sum.
- `total`: the total that the test after a chunk reads is the true one if
  `2^p + K * M` fits the lane.

The bound is sharp. In binary16, `2048 + 1 + 1` stays at 2048 (`Witness.sharp`).
An upper bound alone admits `−2048 − 1 − 1`. Both ties round back to −2048
while the integer total −2050 is exactly representable. The test after
a chunk needs only the upper bound on its total because nonnegative
terms can never go below the starting value.
The accumulator must not start at `-0`: adding `-0` keeps it, while the integer sum
gives `+0` (`Witness.negative_start`).

The proof covers the arithmetic, not the C++ of the pass. It assumes rounding to
nearest, ties to even. LLVM already assumes the default rounding mode outside
`strictfp` functions, which the pass declines. Flags are not modelled.

## What the pass accepts

A single-block loop without side effects, whose floating-point phis are all sums of
integer-valued terms. A term may use conversions from integers, constants, `+`, `-`,
`*`, `fma`, `fabs`, negation and `select`, as long as value ranges show that every
intermediate result is an exact integer of the format. Several sums may share one
loop. A start value that is not a constant is tested at run time.

It declines loops that are short at compile time, reductions that already have
`reassoc`, volatile or atomic loads, stores, sanitizers, `optsize` and loops with an
unknown trip count. Loops below 24 iterations go straight to the original at run time.

## Correctness

| Check | Covers | Does not cover |
|---|---|---|
| [Lean](../AsIf/Optimizations/ExactReduce.lean) | Every list of terms, both tests, binary32 and binary64 | The C++ of the pass |
| `make exact-reduce` | 24 loops, eight input patterns, 16 starting values, up to 262,144 elements ending at an unreadable page, both contraction modes, random loops, 19 shapes that must be declined | Other IR shapes. It is a sample |
| Alive2, [43 queries](../tests/llvm/evidence/exact-refine.jsonl) | The IR of whole loops of a few iterations in binary16, with poison and undefined elements. 28 proved, 11 **unknown** at the time or memory limit, 4 planted defects refuted | Longer loops, binary32 and binary64 |
| [Planted defects](../tests/mutations.py) | Six in the pass, all caught | |

The unknown queries include undefined elements in the negated, squared and fused forms.

Three tests were added because planted defects survived the first version: a total
that climbs past `2^24` and returns within one chunk, a refusal in a later chunk, and
products beyond `2^24` whose difference is small. Later, two planted defects turned out
not to compile, so the runner had counted a failed build as a catch. Both were
rewritten, and a pass defect now has to compile.

**Correction, 2026-12-22.** The first version on `main` (`29d3c267` to `82a7fc4e`)
returned wrong sums for wide binary64 terms. The test after a chunk always used 4,096
terms, and nothing checked that their sum fits 64 bits. With `s += (double)(a[i] >> 11)`
over `uint64_t` and 8,192 elements equal to 2^63, each chunk of 4,096 terms of 2^52
wraps to 0, passes the test, and the loop returned 0 instead of 2^65. Alive2 could not
see it, because its queries use chunks of two. The chunk is now limited so that
`2^p + K * M < 2^63`, `Witness.wraps` states the counterexample, and the loop `wide` and the
planted defect `reduce-wrap` guard it. Only a loop whose terms may reach about 2^51 gets
a shorter chunk. The objects of the timed loops at three levels and of sqlite-vec at two
are byte for byte the same with both versions, so the timings stand.

Alive2 sees each loop only after stock LLVM passes have unrolled and simplified it
(`FLATTEN` in [the driver](../tests/llvm/exact_refine.py)). So a proved query is about
the pass followed by them, and an error that they remove, such as a product with zero
that spreads poison, stays hidden.

The Alive2 record was made at `f7dbed80`. The later change of the minimum length leaves
the pass output for all 43 queries identical.

## Speed

One core of a Ryzen 9 9950X, Clang 23.1.5, two sessions on CPUs 11 and 14, both link
orders and three seeds: 12 cells per comparison, 30 paired blocks each. Every output
equals the stock build's. [Reader](../benchmarks/exact_reduce_evidence.py):
`python3 -B benchmarks/exact_reduce_evidence.py --show 3`.

Whole sqlite-vec queries. A range spans the medians of the 12 cells.

| Query | Target | Against GCC | Against Clang |
|---|---|---|---|
| L2, 768 components (**primary**) | AVX2, the project's flags | 3.61–3.64 | 4.86–4.91 |
| L2, 384 | AVX2 | 3.19–3.23 | 4.45–4.50 |
| Cosine, 768 | AVX2 | 3.22–3.26 | 4.53–4.57 |
| Cosine, 1,536 | AVX2 | 3.31–3.35 | 4.65–4.71 |
| L2, 768 | znver5 | 5.68–5.82 | 10.34–10.49 |
| L2, 384 | znver5 | 4.78–4.95 | 8.50–8.77 |
| Cosine, 768 | znver5 | 6.16–6.28 | 7.15–7.32 |
| Cosine, 1,536 | znver5 | 6.62–6.76 | 7.73–7.89 |

The plan asked for a lower 95% bound above 1.15 on the primary query. The lowest of the
12 bounds is 3.595.

### Losses

34 of 270 comparisons have a cell below 0.95. The plan named all of these cases.

| Case | Speedup |
|---|---|
| 8 iterations, refused by the pass, 15 comparisons | from 0.711 |
| 16 iterations, refused by the pass, 15 comparisons | from 0.808, except `count_d` at SSE2 |
| A start of 0.5, 64 iterations, refused in the loop | 0.919–0.928 |
| Against hand-written VNNI, 768 bytes | 0.389–0.497 |

`count_d` at SSE2 is not a stable measurement. At 16 iterations its cells run from 0.258
to 3.107, and both arms move. The likely cause is branch history, which was not tested.

## Two blocked sets

The first two sets of sessions met the primary criterion and still blocked graduation.
All three are in the archive.

1. **A minimum that was too high.** Loops that need 64-bit lanes had a minimum of 64
   iterations. An int16 energy of 32 iterations paid for the test, gained nothing and
   lost 10%. The minimum is now 24 for every loop.
2. **An accident of memory pages.** One int8 dot product lost up to 38% at 24 to 33
   iterations in one library file, and gained in the other link order. Each call cost
   about 37 more cycles and one more code request to L2. Byte-identical copies of the
   file were fast, and so was the file itself after its cached pages were dropped. Why
   those pages conflict is unknown. The driver now loads a fresh copy of each library
   per seed. The pass did not change, and the plan has no exception for placement.

A driver that loads one file repeats such an accident in every process, on every CPU.
Other benchmarks here load one file per session and were not checked for this. The
[exploratory logs](../benchmarks/evidence/exact-reduce-pages.tar.gz) hold the counters,
the copies and the 512 random code placements, and the one rejected session's manifest.

## Limits

- One machine and one compiler version. Nothing was timed on Intel or Arm.
- At the measured revision sqlite-vec has hand-written x86 kernels for float vectors but
  not for int8 ones. On Arm it has NEON kernels for both. A project that already uses
  an unguarded VNNI kernel should compare the cost of its own range
  guarantee. The faster hand kernel here lacks the pass's run-time test.
- The pass needs value ranges that LLVM can see. A bound known only to the programmer
  does not help.
- The Lean proof is about arithmetic. The C++ is tested, not verified.

## Path to LLVM

A search of LLVM, GCC and the literature found no pass that does this. That is not proof
that none exists. A change to LLVM would belong in `LoopVectorize`, as a reduction kind
for sums whose terms are integers:

1. Without a run-time test, when the trip count and term range already give
   `N * M <= 2^p`. This is small and easy to review.
2. With the chunk test, as a run-time check of the vectorizer, priced by its cost model.
   That would also replace the fixed minimum of 24.

Contacting LLVM needs the maintainer's approval. Nothing has been sent.
