# R's distances, many pairs at a time

[Patch](../benchmarks/r_dist/dist.patch) ·
[Proof](../AsIf/Optimizations/RowTile.lean) ·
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

Each pair still adds its own terms in the order of the columns. So every distance has the **same
bits by construction**, and the compiler can use vector registers. It is plain C with
`#pragma omp simd`, which R already uses for its matrix products. There are no intrinsics and no
dispatch on the processor.

**Result.** TODO after the two sessions: `dist` and `tree` on v1 and v3 with ranges, absolute times, losses.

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
- It needs 16 KiB of stack and one flag for every 32 rows. `binary` needs one bit per value.

## Correctness

The order is covered by a theorem that exists already: `columns_serial` in
[RowTile.lean](../AsIf/Optimizations/RowTile.lean), with one lane per pair and the two values of its rows in that lane.
It holds for any step, so also for rounded sums, fused products, and a sum with a count. It does not cover the C
code, the replacement of a NaN by +0, or the bit counts. These are tested:

| Check | Covers | Does not cover |
|---|---|---|
| `r_dist_bits.py kernel` | 12,000 drawn matrices with 134,683,512 pairs in each of six builds, and 1,200 with 13,307,388 under the address and undefined-behavior sanitizers: GCC and Clang, x86-64, v3 and v4, and GCC without vectors. All six methods, infinities, NaNs of any payload, subnormals, overflow, matrices without columns, the number of warnings | It is a sample |
| `r_dist_bits.py defects` | All 11 planted errors are caught, with R's flags | |
| `r_dist_bits.py inside` | Checksums of whole results inside R, both targets and link orders, attributes included. 300 pairs against the distance of the two rows alone | It is a sample |
| `make check` of R 4.6.2 | Examples, specific and regression tests pass for stock R and for the patch alike, and so do the 23 test files of the stats package | R skips the parts that need recommended packages, which this build does not have |

With `-march=x86-64-v3` GCC fuses the product with the addition in R's loop and in the patch alike, so
the two agree there as well. The results of R with and without that flag differ from each other, as before.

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
