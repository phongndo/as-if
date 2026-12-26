# R's distances, many pairs at a time

[Patch](../benchmarks/r_dist/dist.patch) ·
[Proof](../AsIf/Optimizations/DistBlocks.lean) ·
[Tests](../tests/kernels/r_dist_bits.py) ·
[Plan](../benchmarks/r-dist-plan.md) ·
[Evidence](../benchmarks/r_dist_evidence.py)

```r
hclust(dist(x))
```

R computes `dist(x)` one pair of rows at a time. Each distance is a sum in the order of the
columns, and strict floating-point rules forbid any other order. So every addition waits for the
one before, and the matrix, which is stored by columns, is read along its rows.

The pairs do not depend on each other. The patch lets 32 rows meet 32 rows, four columns at a
time, with the loop over the columns outside:

```c
for (int j = 0; j < 32; j++)
    for (int i = 0; i < 32; i++) {
        double dev = x[i] - y[j];      /* one column of two rows */
        s[j][i] += dev * dev;
    }
```

Each pair still adds its own terms in the order of the columns. Equal
words require the same operations, including contraction choices.
The compiler can use vector registers. It is plain C with
`#pragma omp simd`, which R already uses for its matrix products. There are no intrinsics and no
dispatch on the processor.

**Result.** `dist()` of 2,500 rows with 50 columns takes 21 ms instead of 108 in R 4.6.2 as it is usually built, **4.5 to 5.9 times as fast**.
`hclust(dist(x))` on the same data goes from 184 to 97 ms, 1.8 to 2.0 times. Two sessions on one Ryzen 9 9950X, one thread, 624 runs, no blocking loss.
Each range covers both sessions, three seeds and two link orders. The times are medians. The last column is for R compiled with `-march=x86-64-v3` in both arms.

| Call | R 4.6.2 | Patch | Times as fast | With AVX2 |
|---|---:|---:|---:|---:|
| `dist`, 2,500 x 50 (primary) | 108 ms | 21 ms | 4.5 to 5.9 | 6.9 to 8.5 |
| `hclust(dist(x))`, 2,500 x 50 (primary) | 184 ms | 97 ms | 1.8 to 2.0 | 2.1 to 2.2 |
| `dist`, 2,000 x 10 | 15.4 ms | 5.1 ms | 2.9 to 3.1 | 3.3 to 3.7 |
| `dist`, 2,000 x 100 | 138 ms | 24 ms | 5.2 to 6.3 | 10.1 to 10.5 |
| `dist`, 256 x 1,024 | 38 ms | 3.8 ms | 9.9 to 10.6 | 18 to 21 |
| `dist`, 100 x 20,000 | 115 ms | 13 ms | 8.7 to 9.0 | 14 |
| the same with 1% missing values, 1,000 x 100 | 39 ms | 15 ms | 2.6 to 2.7 | 5.5 to 5.6 |
| with 4 missing values in all, 1,000 x 100 | 31 ms | 8.0 ms | 3.8 to 4.2 | 8.2 to 8.7 |
| `maximum`, 1,000 x 100 | 30 ms | 9.7 ms | 3.1 | 9.9 to 10.4 |
| `manhattan`, 1,000 x 100 | 34 ms | 5.1 ms | 5.9 to 7.4 | 10.2 to 12.8 |
| `binary`, 500 x 100, 50% and 5% ones | 85, 22 ms | 0.54 ms | 155 to 157, 39 to 40 | 459 to 470, 110 to 115 |

**Where it does not help.** With few columns little is left to gain: 1,000 x 2 gives 1.4 to 1.5 and 50 x 4 gives 1.3. In whole calls that do other work the
gain is small: `hclust` on the `iris` data 1.09, on `quakes` 1.12 to 1.14, `heatmap` of 500 x 50 and `cmdscale` of 300 x 20 1.03 to 1.05. For 10 rows of 5 columns
the call costs 1 to 2% more in R's usual build. `canberra`, `minkowski`, and `binary` with missing values keep R's loop and its time, 0.99 to 1.02.

**A small loss that the sessions do not contain.** An audit timed `euclidean` for 8 and 9 rows of 1,000 columns with one missing value. The patch was slower than R there in nearly all
of its timings, by some microseconds a call, and with 16 rows it gained. This was a screen on a host that others used, and it is not archived. Keeping R's loop for fewer than 16 rows with a missing value
would probably repair it. That was not tried.

## What is not new

The package [collapse](https://cran.r-project.org/package=collapse) has the idea in its own function
`fdist()`, for euclidean distances without missing values: one row against all later rows, column by column.
Its results are equal to R's. A
[thread on R-devel](https://stat.ethz.ch/pipermail/r-devel/2017-June/074488.html) of June 2017 named the row access and
the test for missing values as the reasons why `dist()` is slow, and used `tcrossprod()`, which changes results.
New here, as far as our search went, are the blocks, the missing values, the other methods, the patch to R itself and the
checks of every bit.

One row against all later rows is the **simpler alternative**, and in portable C it needs about 25 lines less. In one exploratory run,
which is not archived, it was about as fast as the blocks on plain x86-64 for most shapes, and clearly slower with AVX2 and for 20,000 columns.

## What the patch does

- `euclidean`, `maximum`, `manhattan`, and `binary` for finite data. `binary` stores each row as bits
  and counts them 64 columns at a time.
- A column whose difference is NaN does not count for that pair. It adds +0, which changes no sum,
  because the sums start at +0 and no term is negative. Only blocks with a NaN or an infinity in one of
  their rows pay for the count.
  GCC 14.4, 15.3 and 16.2 turn those blocks into vector code, GCC 13.5 into scalar code. Only GCC 16.2 was timed,
  so with GCC 13 the gain on data with missing values may be smaller or a loss.
- The maximum needs no count: it is still `-DBL_MAX` exactly if no column counted.
- **R's own loop stays** for `canberra` and `minkowski`, for `binary` with missing or infinite values (it warns once per
  value), for fewer than 8 rows, and with more than one thread.
- It needs 16 KiB of stack and one flag for every 32 rows. `binary` needs one bit per value, in whole words of 64 bits for each row.

## Correctness

The order is covered by a theorem that exists already: `columns_serial` in
[RowTile.lean](../AsIf/Optimizations/RowTile.lean), with one lane per pair and the two values of its rows in that lane.
It holds for any step, so also for rounded sums, fused products, and a sum with a count.
[DistBlocks.lean](../AsIf/Optimizations/DistBlocks.lean) covers the replacement of a NaN by +0, for all binary64 words that round to nearest
and without fused products: sums and counts are those of R's loop over the pair (`euclidean_na`, `manhattan_na`), rows of finite values
need no count (`finite_rows`), nor does the maximum (`maximum_eq`), and a pair is stored where R stores it (`first_eq`).
The C code and the bit counts are not proved. These are tested:

| Check | Covers | Does not cover |
|---|---|---|
| `r_dist_bits.py kernel` | 12,000 drawn matrices with 134,683,512 pairs in each of six builds, and 1,200 with 13,307,388 under the address and undefined-behavior sanitizers: GCC and Clang, x86-64, v3 and v4, and GCC without vectors. All six methods, infinities, NaNs of any payload, subnormals, overflow, matrices without columns, the number of warnings | It is a sample |
| `r_dist_bits.py defects` | All 11 planted errors are caught, with R's flags. The build with the sanitizers stops at a planted signed overflow | |
| `r_dist_bits.py inside` | Checksums of whole results inside R, both targets and link orders, attributes included. 300 pairs against the distance of the two rows alone | It is a sample |
| `make check` of R 4.6.2 | Examples, specific and regression tests pass for stock R and for the patch alike, and so do the 23 test files of the stats package | R skips the parts that need recommended packages, which this build does not have |

With `-march=x86-64-v3` GCC fuses the product with the addition in R's
loop and in the patch alike. The sampled results agree within that build.
Fused missing-value arithmetic lies outside the binary64 theorem.
R's results with and without that flag differ from each other, as before.

These tests need R's sources, so CI does not run them. CI checks the proof and the archived sessions.

The build script ends with a stamp of its patch, objects and libraries, and the driver refuses any other build. It also
checks that the loops the patch leaves to R are the same code in both arms.

## Licence

R is licensed under the GPL, version 2 or later. The patch is derived from R's `distance.c`, so
**the patch has R's licence and not the licence of this repository**. It is kept as a separate file with
that note at its top. R's sources, the patched file and the binaries stay in the ignored `build/`.
See [third-party materials](../THIRD_PARTY_NOTICES.md).

## Path to R

`distance.c` in R's development version (4.7.0) was identical to that of 4.6.2 on 2026-12-22, so the patch applies
unchanged. R takes changes as reports with a patch in its bug tracker, often after a discussion on R-devel. This needs the
maintainer's approval. A report should have:

1. The patch, the numbers for R's own build, and the thread of 2017.
2. A regression test that needs no reference values. Two rows alone are too few for the new code, so R's own loop computes them:

```r
x <- matrix(rnorm(40 * 9), 40); x[sample(360, 30)] <- NA
for (m in c("euclidean", "maximum", "manhattan")) {
    d <- as.matrix(dist(x, m))
    for (i in 2:40) for (j in 1:(i - 1))
        stopifnot(identical(d[i, j], c(dist(x[c(j, i), ], m))))
}
```

3. The open questions: more than one thread still uses the old loop, and on 32-bit x86, where R keeps sums in wider
   registers, the last bits could differ. We did not test that platform or ARM.

## Reproduce

```sh
export FC=$(nix build --no-link --print-out-paths --inputs-from . nixpkgs#gfortran.out)/bin/gfortran
nix develop --inputs-from . nixpkgs#R -c benchmarks/r_dist/build.sh R-4.6.2.tar.gz
python3 -B tests/kernels/r_dist_bits.py kernel
python3 -B tests/kernels/r_dist_bits.py defects
python3 -B tests/kernels/r_dist_bits.py inside
python3 -B benchmarks/r_dist.py --check
```
