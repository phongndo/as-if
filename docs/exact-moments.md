# Exact `mean` and `stdev` for Python

[Patch](../benchmarks/cpython/statistics.patch) ·
[Proof](../AsIf/Optimizations/ExactMoments.lean) ·
[Tests](../tests/kernels/python_statistics.py) ·
[Plan](../benchmarks/exact-moments-plan.md)

```python
statistics.stdev([0.1, 0.2, 0.4])
```

For finite built-in floats and integers, Python's `statistics` module can
accumulate the sums for mean, variance and standard deviation exactly
using fractions and Python integers. The patch replaces that part.
To compare final results we also need the same return type and the
same rules for division, square root and rounding.

The patch adds the numbers in C instead, as integers of fixed size:

```c
/* a float is m * 2^k in units of 2^-1074; k = 32 * b + s */
c[b] += d0;  c[b+1] += d1;  c[b+2] += d2;      /* three 32-bit digits of m << s */
```

The digits of the square go to a second row of columns in the same way. No floating-point
operation is used. The columns become two Python integers, and the module's own code
does the rest.

**Result.** `mean` is 3.9 to 5.1 times as fast as in CPython for 10 floats and 58 to 61 times for 1,000. `stdev` is 5.5 to 7.4
and 44 to 47 times as fast. Against repeated `fsum` in plain Python the factors are 2.1 to 2.2 and 6.6 to 7.3
for `mean`, 3.6 to 4.1 and 20 to 22 for `stdev`. A whole program gains only when its lists are long: a tool that reads
numbers and prints their median, `stdev` and `mean` is 1.5 times as fast with 100,000 lines, 1.01 to 1.03 times with 1,000,
and gains nothing with 10.

## Measurements

Two sessions of each suite of the [plan](../benchmarks/exact-moments-plan.md), which was fixed first, on CPU 11 and CPU 14 of a
Ryzen 9 9950X. Calls were timed at `64970ed9` and the program at `7e0af31d`. The
[reader](../benchmarks/exact_moments_evidence.py) replays them from the archives, and `--show` prints every comparison. A range covers the
medians of all twelve cells: three seeds, two link orders, two sessions. The host rejected 13 of the 37 parts that ran.

Speed of the patch on lists of floats, against CPython (`stock`) and against [repeated `fsum`](../benchmarks/cpython/python_only.py) (`python`):

| Numbers | `mean`, `stock` | `mean`, `python` | `stdev`, `stock` | `stdev`, `python` |
|---:|---:|---:|---:|---:|
| 2 | 2.4 to 2.6 | 1.5 to 2.1 | 3.9 to 4.0 | 2.9 to 3.8 |
| 10 (primary) | 3.9 to 5.1 | 2.1 to 2.2 | 5.5 to 7.4 | 3.6 to 4.1 |
| 100 | 15 to 17 | 2.0 to 3.0 | 16 to 17 | 6.4 to 7.3 |
| 1,000 (primary) | 58 to 61 | 6.6 to 7.3 | 44 to 47 | 20 to 22 |
| 100,000 | 113 to 130 | 13 | 81 to 86 | 36 to 42 |

- **Other numbers, 1,000 of them, against `stock`:** integers 19 to 20 (`mean`) and 16 (`stdev`), prices 61 to 66 and 47 to 50, floats of very
  different sizes 157 to 165 and 178 to 187. There the original code works with large fractions.
- **Lists that the patch declines** (`Decimal`, a deque, a list whose last item is `True`): 0.98 to 1.00, so the test costs at most 2%.
- **Losses:** none of the 75 comparisons has a cell below 0.95.

**Where it does not help.** A short program spends its time starting Python and reading its input, as the result above shows. The large
factors are for calls.

## What is proved

[Lean](../AsIf/Optimizations/ExactMoments.lean), for all inputs that the C code accepts:

- `value_digits`, `digits_fit`: the three digits stand for `m * 2^s`, and no shift overflows.
- `value_square`, `square_fit`: the six digit sums stand for the square, and each is at most
  `5 * 2^32`.
- `value_carry`, `carry_lt`: a pass of carries keeps the number and leaves 32-bit columns.
- `exact`: after any terms, with carries at any point, the columns hold the exact sum.
- `no_overflow`: `2^29` terms fit between two passes of carries.
- `in_range`: 68 and 136 columns are enough for every exponent.

The proof is about the arithmetic. It does not read the C code, and it does not cover the
division and the square root at the end, which the patch leaves as they are.

## What the patch accepts

The [helper](../benchmarks/cpython/statistics.patch) accepts nonempty
built-in lists and tuples with exact built-in `float` or `int` items.
Floats must be finite. Integers must fit a signed `long long`, from
−2^63 to 2^63−1 on the tested host. Other containers, iterators, `bool`,
`Decimal`, `Fraction`, subclasses, infinities, NaN and larger integers
all take the original path from the first item.
Nothing in the helper runs Python code, so the restart has no visible effect.

A given mean, as in `variance(data, xbar)`, also takes the original path.

## Findings

- **The sign of a NaN is not stable in the original code.** Repeated calls of `mean` on one
  list with NaN or infinity change it. The patch declines those lists. The tests compare
  such results as NaN and all others by type and bits.
- **Low columns.** The low column of the sum can become zero through a carry while the
  square still has digits there, as in `2^31 + 2^31`. The first draft dropped both. The
  defect is one of the planted ones.
- **A pure-Python version already helps.** [Repeated `fsum` calls](../benchmarks/cpython/python_only.py)
  give the exact sum without new C code. It is a baseline of the plan, because stock Python is
  not the strongest one.

## Correctness

| Check | Covers | Does not cover |
|---|---|---|
| [Lean](../AsIf/Optimizations/ExactMoments.lean) | Digits, squares, carries, column sizes, for all accepted inputs | The C text, the final division |
| `make exact-moments` | Types and bits of six functions on 6,000 lists: ties, subnormals, extreme magnitudes, cancellation, mixed types, subclasses with their own value, NaN and infinity. A sample is also compared with sums of `Fraction` | It is a sample |
| CPython's `test_statistics` | Its own cases, and new ones in the patch | |
| [Planted defects](../tests/mutations.py) | Fifteen in the C code and one in the patch | |

## Prior art

The columns are a small superaccumulator, an old idea (Kulisch; Neal,
[2015](https://arxiv.org/abs/1505.05571)). We searched the CPython tracker for the speed of
`mean`, `stdev` and `_statistics`. [Pull request 28485](https://github.com/python/cpython/pull/28485)
(2021, closed) sped up the Python loop a little.
[Issue 82065](https://github.com/python/cpython/issues/82065) (2019) proposed a C helper for the
integer ratio of one number. We found no proposal that adds the numbers in C. That does not
show that there is none.

## Limits

- The patch is for CPython main at `dd30705c61a7`. It leaves the limited C API, which
  `_statistics` uses today. Staying inside it is possible and slower on long lists.
- The free-threaded build was not tested. The helper holds the list's critical section.
- Nothing was sent to the CPython project.
