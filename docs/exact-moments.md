# Exact `mean` and `stdev` for Python

[Patch](../benchmarks/cpython/statistics.patch) ·
[Proof](../AsIf/Optimizations/ExactMoments.lean) ·
[Tests](../tests/kernels/python_statistics.py) ·
[Plan](../benchmarks/exact-moments-plan.md)

```python
statistics.stdev([0.1, 0.2, 0.4])
```

Python's `statistics` module computes the mean, the variance and the standard deviation
exactly and rounds once, at the end. It turns every number into a fraction and adds Python
integers. The answer is therefore unique, and any other exact method must return the same bits.

The patch adds the numbers in C instead, as integers of fixed size:

```c
/* a float is m * 2^k in units of 2^-1074; k = 32 * b + s */
c[b] += d0;  c[b+1] += d1;  c[b+2] += d2;      /* three 32-bit digits of m << s */
```

The digits of the square go to a second row of columns in the same way. No floating-point
operation is used. The columns become two Python integers, and the module's own code
does the rest.

<!-- TODO(lead): one paragraph of results from the archived sessions, with `mean` and `stdev` at 10 and
1,000 floats against both baselines, and the program at 10, 1,000 and 100,000 lines. -->

**Where it does not help.** A short program spends its time starting Python. In our screens a
command-line tool that prints the median, `stdev` and `mean` of integers gained nothing at
1,000 lines. So the numbers above are for calls and for programs whose lists are long.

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

Lists and tuples whose items are all exactly `float` or `int`, finite, with integers of at
most 64 bits. Everything else runs the original code from the first item: other containers,
iterators, `bool`, `Decimal`, `Fraction`, subclasses, infinities, NaN and larger integers.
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
