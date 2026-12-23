# Running sums over rows in NumPy

[Patch](../benchmarks/numpy_accumulate/accumulate.patch) ·
[Proof](../AsIf/Optimizations/AccumulateLanes.lean) ·
[Tests](../tests/kernels/accumulate.py) ·
[Plan](../benchmarks/accumulate-plan.md)

```python
numpy.cumsum(a, axis=0)
```

NumPy stores the rows of an array one after the other. A running sum down the columns
needs `out[i][j] = out[i-1][j] + a[i][j]`, and NumPy computes it one column at a time. Every
step jumps over a whole row, so each number costs a cache miss in a large array, and no
vector instruction can help.

The patch swaps the two loops when that brings neighbours together:

```c
for (i = 1; i < count; i++)                  /* one block of columns, 64 KiB wide */
    loop(out[i-1], arr[i], out[i], n);       /* the ufunc's own vector loop */
```

Every column still sees the same operations in the same order, so floating-point results are
the same bits. Nothing is reassociated. The one exception is which of two different NaNs
survives, see [Findings](#findings).

<!-- TODO(lead): one paragraph of results from the archived sessions: the calls against both baselines,
and each library function. -->

**Where it does not help.** Arrays with fewer than 32 columns keep the original loop, and so do
sums along the axis that is contiguous in memory: the last one of a C-ordered array, the first one
of a Fortran-ordered array. Narrow arrays would lose. At 2 columns most types were slower by rows in
our screens, by up to a factor of 3.8 against pull request 33591. At 24 columns `timedelta64` still
lost 7% in arrays of 100 rows. At 32 columns that case lay between a loss of 3% and a gain of 17%,
and every other type gained at least 20%.

**With glibc's defaults the gain in a library function can vanish in page faults.**
`threshold_sauvola` allocates 16 arrays in each call. Depending on what the process did before, glibc
gives much of that memory back to the kernel and asks for it again in every call. In our first sessions, which had
the defaults, a call on an image of 720 x 1,280 ran 1.12 to 1.34 times as fast with the patch at two of three seeds. At the
third seed the gain was anything from 0.60 to 1.32, because both builds took up to twice their
time and varied from call to call. Against pull request 33591 it was 1.06 to 1.20 at all seeds. The patch
does not allocate, and all builds ask for the same memory. But such a call can spend more time on page faults than
the patch saves, and which build is hit is a matter of luck. The sessions of the other functions had the same defaults
and no blocking loss. The [plan](../benchmarks/accumulate-plan.md#what-changed) has the counts. The final sessions of the
library functions set two limits of glibc, so that a process keeps its memory:

```sh
MALLOC_MMAP_THRESHOLD_=1073741824 MALLOC_TRIM_THRESHOLD_=4294967296
```

## What is proved

[Lean](../AsIf/Optimizations/AccumulateLanes.lean), for any operation and any element type:

- `lanes_eq`: one column after the other, and rows in blocks of any widths, write the same
  values. This holds for a separate output and in place.
- `dropped`: a version that loses the last block does not. It is a planted defect.

The proof assumes that the inner loop computes the same function for every length and stride.
That is not true for all of NumPy's loops, see below. It does not read the C code.

## What the patch accepts

One output, no casting between steps, loops that never call Python, and at least 32 columns
that are closer together in memory than the elements of one column. The original code keeps:

- **Loops with a second form.** An accumulate has overlapping operands, for which some loops use
  scalar code. Their vector code gives other bits: `power` and `arctan2` call another math library,
  complex `multiply` uses fused operations, `fmax` and `fmin` treat signalling NaNs differently, and
  `xor` of booleans differs for bytes other than 0 and 1.
- **Object arrays, strings and Python functions**, where the order of the calls is visible.
- **An output whose elements overlap each other**, such as rows with stride 0. Original NumPy
  sums those pairwise.

## Findings

- **Which NaN is kept is not defined, and here the patch does change bits.** Where two different
  NaNs meet, `add` and `multiply` can keep the other one, mostly in the last few columns of a row that
  does not fill a vector. The result is NaN either way, with another sign or payload. NumPy's own
  loops do not agree on this: one call of `numpy.add` on released NumPy 2.5.5 keeps the first NaN in
  the full vectors of a `float32` row and the second one in the rest. The tests count such results
  and require everything else to be equal.
- **Pairwise by accident.** The rule for overlapping outputs is there because random tests
  found a difference in the last bit. A stride of 0 turns the original loop into a reduction.

## Correctness

| Check | Covers | Does not cover |
|---|---|---|
| [Lean](../AsIf/Optimizations/AccumulateLanes.lean) | The exchange of the loops, blocks of any width, in place | The C text, the inner loops |
| `python3 -B tests/kernels/accumulate.py` | 40,000 random calls on each build: all ufuncs with two inputs, 22 types, strides, orders, offsets, overlapping outputs, casts, error states, NaN payloads, infinities, subnormals. Also call order, errors, warnings, user types | It is a sample, on one machine |
| `python3 -B tests/kernels/accumulate.py defects` | Ten defects planted in the C code | |
| NumPy's own tests | Its own cases, and new ones in the patch | |

These need a build of NumPy, so `make check` runs only the proof.

## Prior art

The idea is old. Julia's `accumulate!` runs over the leading dimensions inside the scan, and
Eigen scans packets of neighbouring columns. PyTorch merged the same change for its CPU
`cumsum` on 2026-12-09 ([204295](https://github.com/pytorch/pytorch/pull/204295)). For NumPy we
searched issues and pull requests and found no such proposal. That does not show that there is none.
[Pull request 33591](https://github.com/numpy/numpy/pull/33591) keeps the running value of one
column in a register. It is a baseline here, and the two changes work together.

## Limits

- The patch is for NumPy main at `5515fbb2`. Only x86-64 with AVX-512 was tested. The list of
  loops with a second form must be checked again on other processors.
- One thread. NumPy's accumulate has no threads.
- The library functions were timed in processes that keep their memory. With glibc's defaults page faults
  can hide the gain, see above.
- Nothing was sent to the NumPy project.
