# Vector `fmod` without a library

[Pass](../llvm/FRem.cpp) ·
[Proof](../AsIf/Optimizations/Remainder.lean) ·
[Tests](../tests/kernels/frem.py) ·
[Plan](../benchmarks/frem-plan.md)

```c
for (i = 0; i < n; i++) y[i] = fmod(x[i], 360.0);
```

In the tested x86 build LLVM calls libm once per element. For finite
inputs and a nonzero divisor the remainder is exactly representable.
Take the magnitudes `a = fabs(x)` and `c = fabs(y)`. When the rounded
quotient passes the bound for the chosen algorithm, compute

```c
q = trunc(a / c);        // may be one too large, because the division rounds
r = residual(a, q, c);   // exact a - q * c by one of the methods below
if (r < 0) r += c;       // exact
return copysign(r, x);   // includes a zero remainder
```

`FRem` expands this step in vectors for binary32 and binary64. It needs
no special math flag, source change or instruction beyond SSE2.
On binary16, `a = 10` and `c = 1229/4096` give `q = 33`. Rounding the
product before subtracting gives `416/4096` instead of `403/4096`.
Ordinary multiplication and subtraction in the input format would
invalidate the algorithm.

**Result.** `sum(a % 360)` in unmodified DuckDB runs 2.11 to 2.17 times as fast as with
libm on plain x86-64 and 2.75 to 2.82 times with AVX2. Against SLEEF's vector `fmod` it is
3.28 to 3.36 and 1.582 to 1.605 times as fast. Tested DuckDB outputs
matched the stock build. Loops over quotients up to 2^70, and some
of 3 or 4 elements, get slower.

## The three residuals

| Target and type | `a - q * c` | Quotient below |
|---|---|---|
| With FMA | `fma(-q, c, a)` | 2^(p+1): 2^25 or 2^54 |
| Without, binary32 | in binary64, where `q * c` is exact | 2^29 |
| Without, binary64 | `(a - q * hi) - q * lo`, with `c = hi + lo` and 26 low bits in `lo` | 2^26 |

When one lane fails, the vector tries two steps. The first uses
`c * 2^k`, where `2^k` is half the step limit, the second uses `c`.
This reaches nominal limits of 2^49, 2^107, 2^57 and 2^51 respectively.
The scaled divisor must be finite and both rounded quotients must pass.
For failed lanes, including NaNs, infinities and zero divisors, the
[expansion](../llvm/FRem.cpp) restores a scalar libm call when
`errno` is observable and scalar `frem` otherwise.

## What is proved

`a` and `c` are the magnitudes of `x` and `y`. Lean covers all finite `a` and all
finite `c > 0`, with rounding to nearest, ties to even:

- `step_correct`, `split_correct`, `short_correct`: each step returns the remainder
  below its limit.
- `fast_correct`, `slow_correct`: one or two steps and the sign of `x` equal C's `fmod`.
- `fast_wide`, `slow_wide`: the same for binary32 words that are widened to binary64 and
  narrowed again.
- `bounded`: `q * c` never overflows, so the steps need no test for large divisors.
- `sharp` and `split_sharp` give counterexamples at the first rounded
  quotients strictly above the binary16 cutoffs, 4100 and 33.

The proof covers the arithmetic. It does not cover the C++ of the pass or exception flags.

## What the pass accepts

A call to `fmod` or a `frem` in an innermost loop, on `float` or `double`, at `-O2` or
`-O3`. It becomes a call that names vector variants, and LLVM's own vectorizer decides
whether to use them. The calls are expanded at the end of the pipeline, also in the
scalar rest of a vectorized loop. A loop that is not vectorized gets its library call
back.

It declines

- loops in which the remainder feeds the next one, such as `s = fmod(s + x, d)`. Each step
  would wait for a division, while libm returns early;
- loops with another instruction that may read or write `errno`;
- functions that flush subnormals, use `strictfp`, or are built for size.

## Correctness

| Check | Covers | Does not cover |
|---|---|---|
| [Lean](../AsIf/Optimizations/Remainder.lean) | The steps and their limits, for all finite operands | The C++ of the pass, flags |
| `make frem`, binary16 | **All 4,294,967,296 pairs** in each of two test builds, fused and split, including fallback | Production widths and arbitrary lane arrangements |
| `make frem`, binary32 and binary64 | 5,707,719 pairs in each of 12 builds: three x86 levels, with and without `errno` | It is a sample |
| `make frem`, shapes | 53 loops taken, 73 left identical to stock IR | Other IR shapes |
| [Planted defects](../tests/mutations.py) | Twelve in the pass, all caught | |
| DuckDB outputs | 15 columns with special values, nulls, zero divisors and selections equal the stock build's, for two targets | It is a sample |

The [half test](../tests/kernels/frem.py) uses a test-only marker and
forces width 16 on [one loop](../tests/kernels/frem_half.ll). The
[target](../llvm/frem.mk) selects x86-64-v4 for both half builds. The
[driver](../tests/kernels/frem_half.c) compares against binary64
`fmod` narrowed to binary16. It counts comparisons inside the inner
loop and rejects a short sweep. The earlier count credited a full row
per divisor even if a lane was skipped. Neither count proves that every
index was visited exactly once.

Both that driver and the [wider tests](../tests/kernels/frem_pairs.c)
compare result words except when **both operands are NaNs**, where any
NaN passes. The wider tests check `errno` only for calls built to
preserve it, starting from zero and comparing after each loop.

**Undefined inputs are not proved.** Alive2 times out on every `frem` query, even a trivial
one. The pass reads each operand once through `freeze`, and a test checks that in the
IR. With the equality above, that is an argument and not a machine-checked refinement.

Three findings changed the pass:

- Its first versions copied the sign of `x` onto NaN results. The test treated all NaNs as
  equal and passed. DuckDB printed `nan` for `-nan`, which exposed it. The test now
  compares NaN bits subject to the two-NaN exception above. LLVM itself
  does not promise the sign of a NaN.
- A guard against overflow survived its planted defect, because no operands can reach
  it. The proof of `bounded` replaced the guard.
- A vector loop for very large quotients was up to 2.1 times as slow as libm on plain
  x86-64. libm computes those lanes now.

## Speed

Ryzen 9 9950X, Clang 23.1.5. Two sessions on two CPUs, two link orders and three seeds make
twelve cells for each comparison. Ranges cover the medians of all twelve. The
[plan](../benchmarks/frem-plan.md) was fixed first, and
[a reader](../benchmarks/frem_evidence.py) checks its decisions on the archived sessions.

**DuckDB 1.5.5**, 5 million rows, one thread, times as fast as the other build:

| Query | libm, x86-64 | SLEEF, x86-64 | libm, AVX2 | SLEEF, AVX2 |
|---|---:|---:|---:|---:|
| `sum(a % 360)`, **primary** | 2.11 to 2.17 | 3.28 to 3.36 | 2.75 to 2.82 | 1.582 to 1.605 |
| Divisor from a column | 1.74 to 1.80 | 2.93 to 3.02 | 2.33 to 2.40 | 1.51 to 1.56 |
| `FLOAT` | 2.19 to 2.23 | 2.04 to 2.07 | 3.20 to 3.27 | 1.32 to 1.35 |
| Angle wrap | 1.95 to 1.98 | 2.95 to 2.98 | 2.74 to 2.84 | 1.62 to 1.67 |
| Dividends up to 10^6 | 1.81 to 1.90 | 3.29 to 3.36 | 2.36 to 2.41 | 1.58 to 1.61 |
| Dividends up to 10^17 | 1.28 to 1.32 | 1.95 to 1.98 | 3.26 to 3.36 | 2.12 to 2.18 |
| Filter | 1.41 to 1.43 | 1.84 to 1.87 | 1.52 to 1.57 | 1.17 to 1.23 |
| `GROUP BY` | 1.61 to 1.67 | 2.29 to 2.36 | 2.00 to 2.04 | 1.32 to 1.36 |
| No `%` (control) | 0.99 to 1.04 | | 0.97 to 1.00 | |

The lowest 95% bound of the 48 primary cells is 1.561, against 1.15 in the plan. GCC 16.2,
a weak baseline because it uses the x87 instruction, is 2.78 to 3.85 times as slow as the
pass on the primary query.

**Loops** of `x[i] % d[i]` with at least 8 elements:

| Quotients | libm: SSE2 | libm: AVX2 | libm: znver5 | SLEEF: SSE2 | SLEEF: AVX2 | SLEEF: znver5 |
|---|---:|---:|---:|---:|---:|---:|
| binary32, up to 10 | 2.3 to 3.7 | 5.0 to 22.0 | 7.9 to 39.0 | 2.6 to 3.2 | 2.3 to 4.6 | 2.4 to 5.2 |
| binary32, up to 2^20 | 3.5 to 4.8 | 7.2 to 25.4 | 11.3 to 48.2 | 3.5 to 4.3 | 3.0 to 6.8 | 3.2 to 12.5 |
| binary32, up to 2^70 | **0.75 to 0.89** | **0.90 to 0.99** | **0.91 to 1.00** | 1.2 to 1.9 | **0.31 to 0.91** | **0.24 to 0.59** |
| binary64, up to 10 | 2.3 to 3.3 | 5.3 to 10.0 | 6.6 to 18.5 | 4.9 to 5.7 | 2.6 to 4.4 | 3.3 to 4.6 |
| binary64, up to 2^20 | 3.6 to 4.4 | 7.5 to 13.0 | 9.4 to 24.2 | 4.9 to 5.7 | 2.6 to 4.4 | 3.3 to 4.7 |
| binary64, up to 2^70 | **0.72 to 0.79** | 4.1 to 6.9 | 4.1 to 10.1 | 1.4 to 1.7 | 2.1 to 3.7 | 2.1 to 3.2 |

**Losses.** 66 of 834 loop comparisons have a cell below 0.95. No DuckDB comparison does.
All 66 are of the two kinds that the plan names:

- 54 with quotients up to 2^70. The pass tries two steps and then calls libm for each
  element. SLEEF handles that range in vectors, so binary32 falls to 0.247 of its speed.
- 12 with 3 or 4 elements and quotients up to 2^45, down to 0.843.

A program that mostly reduces huge quotients should not use the pass.
Even for smaller quotients, short loops can lose. The loop that feeds
itself is left alone and stays between 0.97
and 1.02.

In 11 comparisons an arm moved by more than 1.25 times between its twelve cells. Ten have
quotients below 1, where libm returns early and its speed depends on branch prediction. All
of them are gains.

**Rejected sessions.** Eight tries came before the four accepted sessions. Two belong to
the replaced plan. Of the other six, the driver rejected five because another
process used a CPU, one of them after 4,897 of 5,004 comparisons, and one was stopped.
Two of their result lines were seen while looking for the cause. None was used.

## Limits

- Undefined inputs, as above.
- One machine and one compiler version. Nothing was timed on Intel or Arm.
- LLVM 23 marks `errno` as a separate memory location. The pass needs that.
- Code size grows: each vector call becomes about 15 to 30 instructions and a shared slow
  path.

## Prior work

The step is known. LLVM's own expansion for targets without `fmod` uses a rounded
quotient, a fused residual and one conditional addition. It scales with `frexp` and
`ldexp`, takes 12 bits of a binary32 quotient per round, and splits vectors into
scalars. [LLVM #67642](https://github.com/llvm/llvm-project/issues/67642) proposes
division, truncation and FMA under fast-math flags, without the addition, and records a
wrong result for it. [SLEEF](https://sleef.org) has vector versions with a documented
range: `|x/y|` below 1e38 or 1e300. They do not set `errno`. LLVM maps vector `fmod` to SLEEF or ArmPL on Arm and
RISC-V only.

The search found no use of the step without scaling up to these limits, no proof of
them, and no exact vector expansion in a compiler. That is not proof that none exists.

## Path to LLVM

1. A vector expansion of `frem`, next to the scalar one in `ExpandIRInsts.cpp`, with the
   common path inline and libm behind it.
2. A cost for it in the x86 cost model, so that `LoopVectorize` stops treating `frem` as
   one call per element. This replaces the pass's own marking.
3. `fmod` calls that may set `errno` need the check for other uses of `errno` in the loop.
   This can follow later, because `-fno-math-errno` already gives `frem`.
4. Refinement for undefined inputs needs an argument that Alive2 cannot check today.

Contacting LLVM needs the maintainer's approval. Nothing has been sent.
