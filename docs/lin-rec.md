# Linear recurrences on words

[Pass](../llvm/LinRec.cpp) ·
[Proof](../AsIf/Optimizations/LinRec.lean) ·
[Tests](../tests/kernels/lin_rec.py) ·
[Refinement queries](../tests/llvm/lin_rec_refine.py) ·
[Plan](../benchmarks/lin-rec-plan.md)

```c
do {                          // walChecksumBytes in SQLite
  s1 += *aData++ + s2;
  s2 += *aData++ + s1;
} while (aData < aEnd);
```

Each step needs the one before, so LLVM and GCC run this loop one pair at a time. But
the step is a constant matrix times the state plus the input, over the integers mod
2^32. So `n` steps are one matrix power times the state plus a sum of weighted
inputs, and that sum has no order. `LinRec` finds such loops, derives the weights
and computes a block at a time. No source change, flag or annotation is needed.

A user would notice the pass in a program that spends its time in such a loop, over long
rows, that nobody has vectorized by hand: SQLite, when it opens a database after a crash
with a large write-ahead log. Commits gain too little to notice, and we timed no queries.

**Result.** Unmodified SQLite recovers its log 1.33 to 1.37 times as fast as with stock Clang or GCC on x86-64-v3, and 1.38 to 1.43
times on Zen 5, with pages of 4,096 bytes. Against the handwritten
checksum the [same recovery](#results) runs at 0.97 times its speed
on x86-64-v3 and 1.00 to 1.01 on Zen 5. At 16,384 bytes the ratios
are 1.49 to 1.74 against stock and 0.95 to 0.98 against hand code.
On plain x86-64 the pass declines the loop.

The parallel form is old: Kogge and Stone (1973) for the prefix form, and handwritten
code for Adler-32 and for this checksum
([nish](https://github.com/amritk/nish), [xqlite](https://github.com/ironpark/xqlite)).
[LLVM #219440](https://github.com/llvm/llvm-project/pull/219440), open, covers one state
with `h = h * c + x`. We found no compiler that takes coupled states or stores, which
is not proof that there is none.

## Contract

Let one iteration be `S' = A S + B x + c` over the integers mod 2^w. Lean proves, for
every width, number of states, matrix and input:

- `block`: `n` iterations give `A^n S + sum_t A^(n-1-t) (B x_t + c)`.
- `lanes`: the weighted sum may be split into lanes and blocks in any way.
- `narrow`: a 64-bit sum of products may be taken in 32 bits if its exact value fits.
- `double`, `scan`, `next`: `log2(n)` shift-and-add steps give each partial state.
- `disjoint`: if the overlap test passes, no store of a block writes an element that
  the block has loaded too early.

Words are a commutative ring, so no input needs a test and the result has equal bits.
The only test at run time is for overlap, in loops that store. If the store comes
before the load in the iteration, it must also miss the element loaded after it
(`Witness.store_first`). The difference of the two addresses wraps, so a store just
below the load looks far behind it (`Witness.wraps`). The pass once had both errors.

An element can have weight zero in one state, as the last word of a block has in `s1`
above. If that element is poison, the loop still keeps `s1` clean, but `poison * 0`
is poison. So the block freezes the loaded vector for such a state. The pass once
missed this too. No test on real numbers can show it. Alive2 did, on a whole loop.

A state may also forget the one before, as in `b[i] = x; s = a[i]`. Its matrix is zero, and
the shift-and-add steps would carry poison from one lane to the next through a product with
zero. The pass once took such loops. A review found it, and the pass now declines them.
Our whole-loop queries had proved them, because the passes that flatten a loop for Alive2
fold a product with zero first. Alive2 refutes the step alone.

The proof covers the arithmetic and the addresses, not poison and not the C++ of the
pass.

## What the pass accepts

A single-block loop with a computable trip count, whose phis are induction variables
or one to eight states of one integer type of 8 to 64 bits. States may use `+`, `-`,
shifts and products by constants, loop invariants, and consecutive loads, all with
the same extension. The body may be unrolled by hand. One store of the single state,
before or after its update, is allowed.

It declines volatile and atomic accesses, other stores, calls, every address space
but the default (so also non-integral pointers, which a collector may move),
sanitizers, `optsize`, `noimplicitfloat` and loops with vectorization disabled.

Blocks come in up to three lengths, each in front of the next. A sum starts with eight
registers of words, or two of bytes, because it must add across its lanes once a block.
Then come a half and an eighth of that. A stored sequence starts with one register,
then a quarter.

The pass also declines a block that is too expensive. The price is LLVM's own, the
throughput cost of every instruction in the block and in the loop. A block must cost
less than 7/8 of the iterations it replaces. The shortest runs at most three times, so
it must cost half or less. Both numbers come from exploratory timings on one CPU.
Without them a generator of 32-bit words ran at less than half its speed on SSE2, which
lacks a 32-bit vector product. The price ignores that a serial product must wait for the
one before, so the rule also declines some blocks that would gain.

A stored running sum needs blocks of more than four words. The plain loop already ends one
element a cycle, so four at a time save little. The pass once took them. Then 32-bit sums on
SSE2 lost a few percent in rows of 32 elements and gained in rows
of 1,024. The new rule gives up that gain, and one for 64-bit sums on AVX2.

A row shorter than one block gains nothing and still pays for the trip count and the
tests. No rule at compile time can avoid that when the length is unknown.

It runs before `LoopVectorize`. Plain sums stay with `LoopVectorize`, and a loop
that LinRec has taken is marked as vectorized, so no loop is transformed twice. A
test compares the assembly of 12 loops that stock LLVM vectorizes. The wide loads
and stores carry no alias metadata, so later passes know less about them, never more.

## Correctness

| Check | Covers | Does not cover |
|---|---|---|
| [Lean](../AsIf/Optimizations/LinRec.lean) | Every matrix, width, block and input. Both forms of the overlap test | The C++ of the pass |
| `make lin-rec` | 45 loops, 6,000 runs each with input and output anywhere in one buffer between unreadable pages, random loops, 25 shapes that must be declined, 12 loops that must keep their assembly | Other IR shapes. It is a sample |
| Alive2, [86 queries](../tests/llvm/evidence/lin-rec-refine.jsonl) | The IR of whole loops of a few iterations on bytes and 16-bit words, four lanes, with poison and one undefined element. One block with any overlap is proved for all of them. 63 proved, 15 **unknown** at the time limit, 8 planted defects refuted | More than one block with overlap, wider words, several undefined elements. An error that LLVM's simplification removes: it runs before the query |
| [Planted defects](../tests/mutations.py) | Eight in the pass, four of which it once had, all caught | |

The [query generator](../tests/llvm/lin_rec_refine.py) uses defined
initial states. General overlap and an undefined element occur in
different queries. Memory may contain poison. To introduce `undef`
the driver stores arguments in local input storage apart from the
output. In the checksum case one block consumes two iterations.
The [record](../tests/llvm/evidence/lin-rec-refine.jsonl) leaves its
three- and four-iteration memory queries unresolved.

## What the pass leaves on the table

For two or more coupled states, handwritten code can do better than weights. By
Cayley-Hamilton the matrix `M` of the checksum has `M^2m = T M^m - I`, with `T` the trace
of `M^m`. So a chunk can be folded into the next two with one product for each vector,
where weights take one for each state. The [handwritten form](../benchmarks/lin_rec_hand.c)
does this. For bytes, zlib-ng and our hash use products of 8 and 16 bits. The pass
widens to words first. Neither is in the pass: both need another shape of loop, and the
first another proof.

## Results

Two sessions of each suite of the [plan](../benchmarks/lin-rec-plan.md), which was fixed first, on CPU 11 and CPU 14 of a Ryzen 9 9950X at
`a545ed18`, one thread. The [reader](../benchmarks/lin_rec_evidence.py) replays them from the archives, and `--show` prints every comparison.
A range covers the medians of all twelve cells: three seeds, two link orders, two sessions. The host rejected 11 of the 59 parts that ran.

**Recovery of SQLite: speed of `pass` against each build**

| Page size | Target | `stock` | `gcc` | `hand` |
|---:|---|---:|---:|---:|
| 4,096 (primary) | x86-64-v3 | 1.33 to 1.37 | 1.33 to 1.36 | 0.97 |
|  | `znver5` | 1.39 to 1.43 | 1.38 to 1.43 | 1.00 to 1.01 |
| 1,024 | x86-64-v3 | 1.19 to 1.20 | 1.19 to 1.21 | 0.99 to 1.00 |
|  | `znver5` | 1.20 to 1.23 | 1.20 to 1.23 | 1.00 to 1.03 |
| 16,384 | x86-64-v3 | 1.50 to 1.62 | 1.49 to 1.63 | 0.95 to 0.96 |
|  | `znver5` | 1.57 to 1.74 | 1.54 to 1.73 | 0.97 to 0.98 |

The lowest 95% bound of a primary comparison is 1.32 at x86-64-v3 and 1.37 at `znver5`. The plan asked for 1.15. On x86-64 without
AVX2 the pass declines the checksum, and all ratios there lie between 0.98 and 1.01.

**Kernels**, rows of 1,024 elements. Speed of `pass` against the faster of `stock` and `gcc`, and against `hand` where it exists:

| Loop | x86-64 | x86-64-v3 | `znver5` | `hand`, v3 | `hand`, `znver5` |
|---|---:|---:|---:|---:|---:|
| checksum of SQLite | declined | 5.2 | 9.3 | 0.63 | 0.61 to 0.66 |
| Adler sums, one loop | 5.9 to 6.1 | 8.6 to 8.9 | 14.4 to 14.8 | 0.62 | 0.60 to 0.63 |
| Adler sums, unrolled by 16 | 5.5 to 5.6 | 6.7 to 6.8 | 7.4 | | |
| Fletcher-4 | declined | 1.5 | 3.6 to 3.7 | | |
| hash, times 31 | 6.4 | 15.4 to 15.5 | 28.4 to 28.8 | 0.26 to 0.30 | 0.31 to 0.51 |
| running sum, 8 bits | 3.6 to 3.7 | 3.5 to 3.6 | 8.8 to 9.1 | 0.67 to 0.68 | 1.22 |
| running sum, 16 bits | 2.4 to 2.6 | 2.4 to 2.5 | 5.7 to 5.8 | 0.77 to 0.78 | 1.20 to 1.21 |
| running sum, 32 bits | declined | 2.0 to 2.1 | 3.2 to 3.3 | 1.20 | 1.29 to 1.30 |
| running sum, 64 bits | declined | declined | 2.4 to 2.5 | 0.77 to 0.78 | 1.54 to 1.59 |
| stored polynomial | declined | 3.4 to 3.5 | 5.2 | | |
| stored generator, 32 bits | declined | 1.6 | 3.4 | | |

The handwritten forms of `sum64` with AVX2 show what the pass leaves by declining. Our own hash and Adler sums are up to four times as fast
as the pass, because they use narrower products.

**Losses.** 148 of the 917 comparisons have a cell below 0.95. None blocks.

- **Short rows, 125 comparisons against `stock`.** 111 have fewer than 32 elements, down to 0.55 for the checksum with 4. 14 have 32 to 48: the checksum
  on `znver5` (0.82 to 0.87), Adler sums unrolled by 16 (0.86 to 0.95), Fletcher-4 (0.90 to 0.95) and a coupled sum (0.88 to 0.94). They pay
  for the tests on entry.
- **One that the plan did not expect:** Adler sums unrolled by 16 on `znver5`, 64 elements, 0.947 to 0.950. The row is half of the longest block there.
- **Against `hand`, 19 comparisons**, one of them SQLite with pages of 16,384 bytes at x86-64-v3 (0.95).
- **Three controls**, 32-bit running sums on x86-64 with 100, 128 and 256 elements, at 0.77 to 0.91 in one link order and 1.00 in the other. The
  pass leaves this loop alone and both arms have the same instructions. This is what the place of a function can do on this CPU, so a gain or a loss of up to a
  quarter in one link order alone says little.

**What came before.** The first plan ended in blocking losses, and the pass was changed. Then two sessions timed a stale library and are void. The
next plan blocked on the three controls above, and its rule was changed after seeing the data. The plan [tells all of it](../benchmarks/lin-rec-plan.md#what-changed-after-the-first-sessions),
and the reader replays both blocked sessions.

## Path to LLVM

1. One state without stores, as a new recurrence kind of `LoopVectorize`. This is where
   [#219440](https://github.com/llvm/llvm-project/pull/219440) already works, for a bare
   load. Widened elements and bodies unrolled by hand would extend it.
2. Coupled states: the same reduction with a matrix of weights. This is what SQLite needs.
3. Stored partial states: a new recipe with shift-and-add steps. LLVM's run-time overlap
   checks would replace the test here.
4. The price of a block from the cost model of the vectorizer, which knows the latency of
   the serial chain. That would replace the two fixed thresholds.

SQLite could also take the [handwritten form](../benchmarks/lin_rec_hand.c) of the checksum
directly, which needs no compiler. Contacting either project needs the maintainer's approval.
Nothing has been sent.
