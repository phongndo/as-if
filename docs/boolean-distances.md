# Boolean distances in scipy.spatial

[Patch](../benchmarks/scipy_distance/bits.patch) ·
[Proof of the counting](../AsIf/Optimizations/ByteCounts.lean) ·
[Proof of the sums](../AsIf/Optimizations/PairCounts.lean) ·
[Plan](../benchmarks/boolean-distances-plan.md) ·
[Record](../benchmarks/evidence/boolean-distances-screens.json.gz) and [its reader](../benchmarks/boolean_distances_screens.py)

**A patch that lets SciPy count rows of zeros and ones 64 columns at a time returned the same bytes in every comparison, but it failed its own confirming run twice: calls on tiny tables got slower. No official session was run, and none will be under this plan. Nothing on this page is a claim about speed or a recommendation for upstream.**

`pdist` and `cdist` compare two such rows one column at a time, in `float64`. The patch packs the rows into bits, counts the ones that two rows have in common, and computes the distance from the counts. It covers seven metrics without weights: `jaccard`, `hamming`, `dice`, `rogerstanimoto`, `russellrao`, `sokalsneath` and `yule`.
In one exploratory run on one CPU, a few lines of NumPy already gave 0.47 to 0.93 of the patch's factor on tables from 500 rows and 64 columns on, see [below](#what-was-seen-for-larger-tables).

## Why it stopped

The rule was written before the scan that set the limits of the patch: next to these limits and in tiny tables, no cell may be more than 5% slower than SciPy's wheel while a second copy of the wheel is within 2%. A cell is one metric, one kind of table and one shape. There were 1,239 on each of two CPUs.

| Try | Cells that failed, CPU 11 and CPU 14 | Unclear, second copy off by more than 2% | Lowest ratio of those that failed | Which |
|---|---|---|---:|---|
| 1 | 38 and 39 | 0 and 0 | 0.89 | 3 to 8 columns |
| 2, the patch asks for the columns first | 26 and 22 | 13 and 14 | 0.921 | 3, 5 or 8 columns, or one pair of rows with 47 |

In the second try these calls took 19 to 53 ns more, on calls of 0.33 to 0.78 microseconds. In all of them the patch stops at the number of columns and runs SciPy's old loop. So a table with few columns gains nothing and may pay for the patch.

**The cause is open.** Three diagnoses followed:

- **Instructions** (on a busy host, where only the counts are exact). Such a call runs 9 to 18 instructions more than SciPy's own source built in the same way, of some thousands. That is too little to explain the time.
- **The compiler builds functions differently that the patch does not touch.** With the patch in the same source file, GCC 14.4.0 made other machine code for 54 of the 330 functions that both builds have. 28 of them name none of the seven metrics. Among these are pybind11's dispatcher, its conversions of arrays, SciPy's `get_descriptor`, and `pdist` for the seven other metrics. Their `cdist` keeps its code but calls such functions.
  So no method of the patched module runs the same code as before, and **the study had no valid control**: the plan had named `euclidean` and `cityblock`.
- **The place in memory** (quiet host, 945 cells, all with fewer than 48 columns). Every module was loaded from two files, and the patch also in a build with 368 of 542 functions at other places. The table counts the cells below 0.95 against SciPy's own source built here, for the two files:

<!-- tiny -->
| Module | CPU 11 | CPU 14 | Median extra time a call |
|---|---:|---:|---:|
| SciPy's wheel | 67, 35 | 32, 32 | -0.4 to 4.8 ns |
| Unpatched source, second file | 4 | 5 | -1.8 to 5.4 ns |
| Patch | 129, 202 | 32, 39 | 5.4 to 16.6 ns |
| Patch, functions at other places | 24, 32 | 89, 16 | -2.0 to 8.2 ns |
<!-- end of tiny -->

Two files with the same bytes give different counts, and which build of the patch is worse depends on the CPU and the file. So the place explains a part. But the median call of the patch is slower than that of the unpatched source in all four runs, and that part is not explained. Single cells are far lower than the medians: down to 0.862 for the patch, and to 0.873 for the unpatched wheel.

**The six other metrics lose in tiny calls too**, although the patch does not name them (`minkowski` was not timed). In that run their median was 0.96 to 0.98 of the speed of SciPy's own source.

## What was seen for larger tables

**Exploratory, from one run on CPU 11 with 5 rounds.** It timed the form of the first try. The form of the second try has the same counting code, asks for the number of columns earlier, and was not timed on these tables. Times faster than the wheel for `pdist` of booleans, one thread:

<!-- quiet -->
| Metric | Rows x columns | Patch | Matrix product by hand | `bitwise_count` by hand |
|---|---|---:|---:|---:|
| `jaccard` | 500 x 100 | 27.7 | 8.6 | 13.9 |
| `jaccard` | 2000 x 1024 | 107 | 60.0 | 35.1 |
| `jaccard` | 100 x 20 | 1.0 | 1.6 | 1.1 |
| `hamming` | 100 x 20 | 1.0 | 0.5 | 0.3 |
| `hamming` | 500 x 100 | 6.2 | 4.5 | 4.2 |
| `hamming` | 1000 x 64 | 4.5 | 3.9 | 4.2 |
| `hamming` | 2000 x 1024 | 26.2 | 16.3 | 8.8 |
| `dice` | 500 x 100 | 11.9 | 6.6 | 7.2 |
| `rogerstanimoto` | 500 x 100 | 7.8 | 5.1 | 4.7 |
| `russellrao` | 500 x 100 | 26.9 | 18.3 | 17.0 |
| `sokalsneath` | 500 x 100 | 101 | 60.7 | 59.2 |
| `yule` | 500 x 100 | 44.8 | 19.6 | 21.1 |
<!-- end of quiet -->

- Both ways by hand count the common ones of all pairs of a block of rows, with a matrix product in `float32` or with `numpy.bitwise_count` on packed rows. They take the last step in `float64`, in the order of SciPy's formula. They returned the same bytes in every case of that run.
- From 500 rows and 64 columns on, the patch was 1.1 to 2.1 times as fast as the better of the two. Below 48 columns it keeps the old loop. There a user's own lines can win, as for `jaccard` at 100 x 20, or be two to three times slower than the wheel, as for `hamming` (0.48 and 0.33 times its speed).
- OpenBLAS used AVX-512 on one thread. The patch is plain x86-64, as SciPy's wheels are.
- What the patch would have added is that `linkage`, `DBSCAN` and other callers of SciPy get this without a change. Whole programs were **not timed**.

**Found on the way:** `dice` on SciPy's main branch (`7c9d9f73`) took 9.5 times as long as in 1.18.1 for 500 x 100 and 9.6 times for 2000 x 1024, both built here and timed in the same run, with equal results. The change is in `DiceDistance` of `distance_metrics.h`, where products became comparisons with a test for NaN. Nothing was sent to SciPy.

## Why the bytes are the same

A pair of such rows has four kinds of columns: a one in both, only in the first, only in the second, in neither. Every metric adds a term for each column, and here each term is 0 or 1. The sums are whole numbers, so nothing is rounded up to 2^53 columns, and the order does not matter.
`distance_metrics.h` already has each metric with weights. The patch calls that formula for one column of each kind, with the number of such columns as the weight. So it has no formula of its own, and no value of its own for 0/0:

```cpp
auto acc = map(T(1), T(1), count.both[i]);
acc = reduce(acc, map(T(1), T(0), count.only_x[i]));
acc = reduce(acc, map(T(0), T(1), count.only_y[i]));
acc = reduce(acc, map(T(0), T(0), count.neither[i]));
out.data[i] = project(acc);
```

**This needs finite terms.** A prototype did the same for `minkowski`, and with p = -1 six random calls gave NaN: the term is infinite for equal values, and a kind of column that does not occur adds zero times infinity. So the metrics for numbers are not in the patch.

**Which calls take bits:** no weights, at least 48 columns, and every value 0, -0 or 1. A `bool` table always qualifies, and every byte that is not zero is true, as NumPy reads it. Another type is converted first, as today, and needs at least 100 pairs for each of its rows.
If `out` may overlap an input that is not `bool`, the old loop runs, because it reads what it has just written.

## Evidence map

**1. Scope of the proofs.** Two Lean files, for `float64` rounded to nearest and without fused operations. They cover Lean definitions, not the C++ code.

- `ByteCounts.common_eq`: the loop over blocks of 31 words gives the number of ones, for every list of words of 64 bits. `ByteCounts.too_long`: 32 words of ones give a wrong count.
- `PairCounts.from_ones`: the four counts follow from the ones in each row and in both.
- `PairCounts.weighted`: for up to 2^53 columns and a term that is 0 or 1 for each of the four pairs of values, the sum over the columns from left to right is the same word as the sum of the four products. `PairCounts.too_many`: at 2^53 the old sum stands still when it adds one more.
- That the C++ functions are these definitions: by reading only. How a row is packed, and the last step of each metric from the sums to the distance: tested only.

**2. Compiled bytes.** Proved: ABSENT for every module. Tested only:

<!-- modules -->
| Module | SHA-256 |
|---|---|
| The wheel's `_distance_pybind`, SciPy 1.18.1 | `fe15dc6c6382a282717337e54a59bcbded4d5b5729badfca86cac449eac6510b` |
| Its source, built here | `b0f2fb0b3073ab663bb707f9f0a6e0c84e80c99f72fdba3afd6c9c1d06125e95` |
| Patch, form of the second try, the last one | `74cc316cc58194384510fddb1ae95f16932122b8a2f0ad54158fded214b765c7` |
| Patch, functions at other places | `26ff2880d24043dbdd8b0e848ec5a50d61c5f80501d96fe8f84515609cec5589` |
| Patch, form of the first try, timed in the table of gains | `f3421345fb4fe7389109eacafb3eff0664cdb202304402e51d894a511c75bc85` |
| Patch on SciPy's main branch | `e268f053082c949f8c18359b17d2ebe902b608923f38a70954c7ad27c72b959e` |
<!-- end of modules -->

The build with functions at other places is a diagnosis. The plan had asked for every function to move by 16 bytes, and 191 of 427 did not. It was timed and was not in the comparisons of results. The unpatched source built here has 92.6% of the instructions of the wheel's module (GCC 14.4.0 here, 14.2.1 there).

**3. Hardware and coverage.** One AMD Ryzen 9 9950X, Linux. Every check of results is a **sample**, none is exhaustive:

- 12,000 random calls, each compared in four pairs of modules: the patch, and the same patch with limits that a test can set, against the wheel and against SciPy's main branch built here. 0 of 48,000 comparisons differ in result, warnings, type and text of errors, or the inputs afterwards.
- 25,700 border cases on each of the two sources, 0 faults: both sides of each limit, one odd value (NaN, infinities, the neighbours of 1, subnormals, -0.0) next to the borders of words and groups of rows, weights, `out` in the memory of a table, odd bytes in booleans, and today's values for 0/0.

**4. Performance.** Baselines: the wheel, the unpatched source built here, and two ways by hand in NumPy. The runs were screens on a quiet host: one run of 5 rounds on CPU 11 for the gains, and two tries on CPU 11 and CPU 14 for the tiny tables. Second session on another day: ABSENT. Planned layout: ABSENT, only the diagnosis above. Official sessions: ABSENT.

**5. Adversarial controls.**

- 54 errors planted in the C++ code of the last form, one at a time: 54 found, 0 missed.
- The unpatched copy: 0 of 6,000 random calls differ from the wheel. As a control for speed there is none, as said above.
- Sanitizers: ABSENT for the last form. On an earlier form a planted read of one word too many was found, and the run with undefined behaviour checked stopped in the old loop for `long double` (`canberra`, a misaligned reference in `views.h`), which the patch does not touch. The unpatched source was not run for comparison, so this is no clean result.
- SciPy's own tests: ABSENT. One attempt on an earlier form found no tests to run.
- One independent reading of page, plan, patch and record on 2026-12-24. It computed the numbers of the tables again from the raw record. Nothing was run on the modules, so an independent run is ABSENT.

**6. Remaining gaps.** The cause of the slower tiny calls. Other compilers, fused builds, big-endian machines, MSVC and other CPUs. The memory that the patch needs. Whole programs. Versions of pybind11 other than 3.0.4 with the last form. One count is also open: in one of 18 repeated runs of an earlier form, one call of 6,000 took the other path, with the same result.

**7. What is left.** To close this round: nothing but the integration of these files. Future research: the next section.

## Future research

**The new code in a source file of its own**, so that GCC no longer changes the functions around it. SciPy already builds modules from several files (`_ckdtree` from seven), and the test for the number of columns could stay inline. This form was not compiled. Its conditions were settled before the last run:

- the same functions and the same limits of 48 columns and 100 pairs, and no other tuning,
- every function that the patch does not name has the same machine code as in the unpatched build, with everything that it calls. If not, the form is dropped,
- then the confirming run again, with all 1,239 cells, the other metrics as well, and no softer limit. A third failure ends the idea.

A new plan is needed first. It should show on copies of one file that such calls can be measured at all: here two files with the same bytes already gave different counts.

## What others have proposed

Issue [18537](https://github.com/scipy/scipy/issues/18537) and RFC [21645](https://github.com/scipy/scipy/issues/21645) ask for faster boolean metrics. Issue [19454](https://github.com/scipy/scipy/issues/19454) proposes the library SimSIMD as an optional backend and shows its bit-level Hamming and Jaccard for two vectors, and a
[comment in the RFC](https://github.com/scipy/scipy/issues/21645#issuecomment-2395214194) names packed bit matrices as an input format that users could pass. We found no patch, and no proposal that SciPy packs ordinary boolean input by itself (searched 2026-12-24). The search covered the issues and pull requests of SciPy on GitHub, not the mailing list, the forum or forks.
