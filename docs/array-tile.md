# DuckDB's vector distances, several rows at a time

[Kernel](../benchmarks/duckdb/array_tile.hpp) ·
[Patch](../benchmarks/duckdb/array_tile.patch) ·
[Proof](../AsIf/Optimizations/RowTile.lean) ·
[Tests](../tests/kernels/array_tile.py) ·
[Plan](../benchmarks/array-tile-plan.md) ·
[Evidence](../benchmarks/array_tile_evidence.py)

```sql
SELECT i FROM t ORDER BY array_cosine_distance(v, q), i LIMIT 10;
```

Without an index, DuckDB computes one distance per row. Each distance
uses sums in index order. Preserving that order leaves a dependency
between successive additions even when the products can run in parallel.

The rows do not depend on each other. The patch adds 8 rows of `FLOAT` at once with SSE2,
or 16 with AVX, and each lane of a vector holds the sum of its own row:

```c
v[r] = load(row[r] + i);     // for each row r of a square
transpose(v);                // v[c] now holds column i + c of all rows
sum = sum + v[c] * w[c];     // for each column c, in index order
```

Every row gets the additions of the scalar loop in the same order.
Equal result words require the **same operation at each step**, including
the same choice about fusing multiplication with addition. The GCC tests
on targets with FMA need `-ffp-contract=off`. Even then, the sign and
payload of a NaN can [differ](#correctness).

**Result.** DuckDB finds the ten nearest of 49,152 vectors of width 576 by cosine in half the
time. Against the faster stock build the patch runs 1.98 to 2.08 times
as fast on plain x86-64 (Clang) and 2.17 to 2.20 times with AVX2 (GCC).
No query lost more than 2.6% against a stock build. The kernel from
DuckDB pull request 28386 changes results. It is up to 1.25 times as fast as the patch for L2 and dot
products, and slower than the patch for cosine on plain x86-64.

## What the patch does

- It covers `array_distance`, `array_inner_product`, `array_negative_inner_product`,
  `array_cosine_similarity` and `array_cosine_distance` on `FLOAT[n]` and `DOUBLE[n]`.
- DuckDB hands over up to 2,048 rows. The patch first collects pointers to the rows that are
  not null, then works in blocks. The stock loop computes the rest of the rows.
- If one side is the same for all rows, as in a search, its norm is summed once.
- Each row is a stream of its own for the hardware prefetcher, too many for it. So a
  block prefetches the rows of the next one.
- Rows with fewer than 16 elements, or fewer than 32 if both sides are columns, stay in the
  stock loop. They do not repay the transpose.
- Errors for null elements are raised as before.

A call uses 40 KiB of stack for the pointers and row numbers.

## Correctness

The [Lean proof](../AsIf/Optimizations/RowTile.lean) covers the idea for any step function, so also
for rounded sums, with fused products or without. The four transposes, copied shuffle by
shuffle, are transposes (`transpose2`, `transpose4`, `transpose8`). Every lane ends with the
state of the scalar loop over its own row, for any length (`fold_eq`, `tiles`). The norm of a
fixed row can be summed once (`cosine_eq`), and the two sides can be swapped (`swap`).

The C++ is not proved. It is tested:

| Check | Covers | Does not cover |
|---|---|---|
| `array_tile.py kernel` | 7,102,919 rows in each of five builds: Clang for x86-64, x86-64-v3 and znver5, GCC for two of them. Widths 1 to 800, both types, all five functions, infinities, NaNs, subnormals, ties | It is a sample |
| `array_tile.py defects` | 9 planted errors in the kernel, all caught | |
| `array_tile.py duck` | Every row of 2,100 queries, for two targets and two link orders: 14 widths from 1 to 576, null rows, a constant on either side, filters. One error planted at the call site is caught | It is a sample |

These tests need DuckDB's sources or libraries, so CI does not run them. CI checks the proof
and the archived sessions. The timed [nearest queries](../benchmarks/array_tile.py)
return ordered row IDs. Those can agree even when the distances differ.
The separate [DuckDB tests](../tests/kernels/array_tile.py) compare the
distances themselves.

**NaN.** Both versions give NaN for the same rows. If two NaNs are added, the hardware keeps
the first operand, and C++ does not say which one that is. So the sign and payload could
differ. The patch repeats rows with a NaN result in the stock function. With Clang all bits
were then equal in every test. GCC orders the operands differently in two copies of one
function, so a few NaNs still differed on plain x86-64, and many more with AVX.

**GCC with FMA.** GCC fuses products only in the parts of the stock loop that it did not
vectorize, so its own results depend on its version. There the patch equals the stock
build only with `-ffp-contract=off`. Plain x86-64, which released binaries use, has no FMA.

## Speed

Two sessions, on CPU 11 and CPU 14, followed the [plan](../benchmarks/array-tile-plan.md) at
revision `36c51efc`. Both were accepted at the first try. Each cell holds the lowest and the highest
median of 12 runs: two sessions, two link orders, three query vectors.

Ryzen 9 9950X, Clang 23.1.5, GCC 16.2, DuckDB 1.5.5 in memory, one thread. How many times as fast the
patch is, with losses above 5% in bold:

| Query | Clang, x86-64 | GCC, x86-64 | `lanes`, x86-64 | Clang, AVX2 (weak) | GCC, AVX2 | `lanes`, AVX2 |
|---|---:|---:|---:|---:|---:|---:|
| Ten nearest, cosine, **primary** | 1.98–2.08 | 2.11–2.21 | 1.17–1.20 | 3.28–3.37 | 2.17–2.20 | 0.95–0.97 |
| Ten nearest, L2 | 1.97–2.04 | 1.98–2.02 | **0.88–0.90** | 3.51–3.67 | 2.08–2.14 | **0.87–0.88** |
| Ten nearest, dot product | 2.03–2.09 | 2.05–2.09 | **0.90–0.91** | 3.27–3.43 | 1.99–2.09 | **0.80–0.87** |
| Rows above a similarity | 2.06–2.15 |  |  | 3.45–3.52 |  |  |
| Cosine of two columns | 1.47–1.51 |  | 0.97–1.00 | 2.37–2.41 |  | **0.90–0.93** |
| 24 of every 64 rows | 1.59–1.64 |  |  | 2.37–2.45 |  |  |
| Cosine, 384 wide | 1.88–2.03 |  | 1.16–1.20 | 3.13–3.20 |  | 0.96–0.99 |
| Cosine, 128 wide | 1.59–1.69 |  | 1.17–1.21 | 2.33–2.40 |  | 1.02–1.05 |
| L2, 128 wide | 1.43–1.48 |  | **0.92–0.95** | 2.00–2.08 |  | **0.90–0.93** |
| Cosine, 16 wide | 1.15–1.18 |  | 1.29–1.33 | 1.12–1.14 |  | 1.24–1.27 |
| L2, 16 wide | 1.05–1.07 |  | 1.01–1.04 | 1.10–1.12 |  | 1.03–1.04 |
| Cosine, `DOUBLE`, 576 wide | 1.43–1.46 |  | 1.23–1.27 | 2.40–2.51 |  | 1.10–1.12 |
| L2, `DOUBLE`, 576 wide | 1.41–1.45 |  | **0.94–1.00** | 2.37–2.44 |  | **0.88–0.92** |
| L2, `DOUBLE`, 128 wide | 1.18–1.23 |  |  | 1.67–1.78 |  |  |
| L2, 3 wide (stock loop in both) | 0.97–1.00 |  |  | 0.98–1.00 |  |  |
| No array function (control) | 0.99–1.01 |  |  | 0.99–1.01 |  |  |

- **The primary comparison holds.** The lowest 95% bound of its 48 cells is 1.943, and the plan asks for 1.15.
- **All losses above 5% are against `lanes`**, in nine of 22 comparisons. The plan names each of them. No
  comparison with a stock build blocks, and no arm moved by more than 1.25 times.
- With AVX2, Clang fuses each product with its addition. That doubles the latency of the chain, so
  Clang's stock build is a **weak** baseline there and GCC's is the strong one.
- A patched query takes 7.4 to 8.1 ms at this width. In the exploratory runs about half of that was the
  scan of the column, which no arm changes.

## Limits

- One machine. Nothing was timed on Intel, Arm or with more than one thread.
- The vectors are a real matrix, but not the output of an embedding model.
- `list_distance` and the other list functions, whose rows differ in length, are unchanged.
- A table in which most results are NaN gets slower, because those rows are computed twice.
- MSVC and GCC before version 12 lack the shuffle builtin and keep the stock loop.

## Prior work

The method is known. It is outer-loop vectorization with a transpose. PDX (Kuffo, Krippner and
Boncz, [arXiv 2503.04422](https://arxiv.org/abs/2503.04422)) sums dimension by dimension over
blocks of 64 rows in a stored transposed layout. It reports that transposing during the
query with gathers was 13 times slower on average on Zen 4. It does not discuss equal bits.

[DuckDB pull request 28386](https://github.com/duckdb/duckdb/pull/28386) keeps one row at a
time and splits its sum into 16 partial sums. Its description says that results
of 16 or more elements can change in the last bits. The `lanes` arm uses
its kernel with the original row reader.

## Path to DuckDB

1. The pull request above touches the same functions, so its reviewers should see both. The
   question is whether equal results are worth more than the time that partial sums save on L2
   and dot products of 128 or more elements, up to 20%.
2. The patch adds 297 lines with compiler builtins. DuckDB may prefer plain loops that
   compilers vectorize, or Highway.

Contacting DuckDB needs the maintainer's approval. Nothing has been sent.
