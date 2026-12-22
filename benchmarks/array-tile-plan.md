# Vector distances in DuckDB: plan

Written on 2026-12-22, before the runs. Exploratory screens on the same machine guided it
and are not evidence.

**Question.** DuckDB computes the distance of a row to a query vector as one strict sum in
index order. The [patch](duckdb/array_tile.patch) computes 4 to 16 rows side by side and
returns the same bits. How much time does that save in whole queries, against the stock
build and against the open pull request that splits each sum?

## Builds

DuckDB 1.5.5 with its own release flags, for plain x86-64, as released binaries are built,
and for `x86-64-v3` (AVX2 and FMA). Only the unit with the array functions differs.

| Arm | Meaning | Results |
|---|---|---|
| `stock` | Clang 23.1.5 | |
| `gcc` | The stock unit from GCC 16.2, which vectorizes strict sums in order | On `x86-64-v3` other bits than Clang, because it fuses other products |
| `tile` | Clang with the patch | Equal to `stock` |
| `lanes` | Clang with the kernel of [pull request 28386](https://github.com/duckdb/duckdb/pull/28386): 16 partial sums per row. Not its new row reader | **Changes results** for 16 or more elements |

**The strongest baseline** with DuckDB's own results is the faster of `stock` and `gcc`. On
`x86-64-v3` Clang fuses each product with its addition, which makes the chain twice as slow
as on plain x86-64. So `stock` is a **weak** baseline there. `lanes` is a comparison and not a
baseline, because it answers a different question.

## Workload

Sixteen queries over 49,152 rows in memory, one thread. The vectors are the token
embeddings of SmolLM2-135M, 576 wide, scaled to unit length. That is a real matrix, but not
the output of an embedding model. Shorter vectors are its first 384, 128, 16 and 3 columns.
The query vector is one of the rows and changes with the seed.

- **`cosine`, `l2`, `dot`**: the ten nearest rows. They return row numbers, which are the same in
  every arm. The test compares the distances themselves.
- `range`, `pairs`, `filter`: rows above a similarity, two columns, 24 of every 64 rows.
- `w384`, `w128`, `w16` and `w3`, and `DOUBLE` at 576 and 128.
- `none`: a control without an array function.

**Shapes the patch leaves to the stock loop**: fewer than 16 elements against one vector, fewer
than 32 between two columns, and fewer rows than one block. In the screen of 14 widths these
lost up to 19%. So `w3` runs the stock loop in both arms and is a second control.

## Protocol

As in the [plan for `fmod`](frem-plan.md): paired blocks, 30 per comparison, two link orders,
three seeds, a fresh copy of every library for each seed, byte equality of every output,
sessions on CPU 11 and then CPU 14 at one revision. A session is repeated only if the
driver rejects it, and each rejection is listed.

## Decisions

- **Primary**: `cosine` for both targets, `tile` against `stock` and against `gcc`. It counts if the
  95% interval of all 48 cells lies above 1.15.
- A comparison is a loss if the median of any cell is below 0.95. All are listed.
- **Expected losses** against `lanes` only: `l2`, `dot`, `pairs`, `l2-w128` and `double-l2`, down to about 0.8. One partial
  sum per lane needs no transpose.
- A loss against `stock` or `gcc`, or in a control, **blocks** graduation until the patch
  changes, with a new plan and new sessions. There is no exception for placement.
- Comparisons in which either arm differs by more than 1.25 times between its twelve cells
  are listed, whichever arm it favors.
