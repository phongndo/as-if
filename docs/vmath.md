# Correctly rounded vector math without a rounding test

[AVX-512 kernels](../kernels/x86_64/vmath_avx512.h) ·
[AVX2 kernels](../kernels/x86_64/vmath_avx2.h) ·
[Generator](../tests/kernels/vmath/generate.py) ·
[Tests](../tests/kernels/vmath/check.c) ·
[Plan](../benchmarks/vmath-plan.md)

```c
__m512 y = as_if_tanhf_rn16(x);  // the correctly rounded tanh of 16 floats
```

Vector math libraries trade accuracy for speed. glibc's libmvec allows an error of 4 units
in the last place, SLEEF's better functions 1.0. Their results change with the library, its
version and the vector width.

These kernels return the one correct result, rounded to nearest, for tanh, softplus, cbrt,
erf and gelu. Each is a single binary64 evaluation and one conversion to binary32. There
is no test for difficult cases, no branch, no gather and no second path.

**Result.** *pending*. **glibc's
libmvec is faster**: *pending*. It rounds *pending* of these results wrongly,
SLEEF u10 *pending* and the kernels none. All 2^32 inputs were compared with this repository's
scalar core, for every kernel.

Nothing in the method is new. Only its use for erf, cbrt, softplus and gelu was not found
elsewhere. This repository already had [correct vector
versions](math-core-cr.md#other-ports) of all five for AVX-512, which call scalar code for
difficult lanes. Those are *pending* times as slow as these.

## Why no rounding test is needed

A binary64 value within a few units of the exact result rounds to the wrong binary32
number only if a rounding boundary lies between the two. On average the nearest boundary is
2^27 units away. The usual cure for the rest is due to Ziv: test how close the boundary is
and repeat the few difficult inputs more accurately. In vectors the test costs time for
every lane.

binary32 has few enough inputs to know the difficult ones. For each function a
[program](../tests/kernels/vmath/hard.c) lists the inputs whose exact result is within
2^-15 half units of a boundary, which is 2^13 units of binary64: 7,772 for tanh, 15,937
for softplus, 14,959 for gelu and 26,098 for erf, whose list is wider in one range. cbrt
needs no fit. For such an input the kernel's value has to be on the right side of one
known number. With the kernel's own reduced argument, that is one linear condition on the
coefficients. A linear program then finds the coefficients with the largest margin, as
[RLIBM](#prior-work) does. The conversion at the end rounds correctly, and nothing has to
be tested at run time.

The conditions leave out the rounding errors inside the polynomial. After the fit two
listed inputs of tanh and one of softplus were still wrong, and [random
changes](../tests/kernels/vmath/tune.c) in the last digits of the table repaired them.

## The kernels

| Function | Formula | AVX-512 | AVX2 |
|---|---|---|---|
| tanh | `m / (m + 2)`, `m = e^(2a) - 1`, `a = abs(x)` | 8 scales, degree 5 | the same |
| softplus | `max(x,0) + 2 atanh(s)`, `s = e / (2 + e)`, `e = e^-abs(x)` | degree 8 in `s^2` | the same |
| erf | polynomials in cells | 16 cells of `a (5.75 - 0.46a)`, degree 8 | `a Q(a)`, 4 cells, degree 14 |
| gelu | `max(x,0) - a e^(-a²/2) R(a)` | 16 cells of `1/(a+3)`, degree 7 | 4 cells of `1/(a+5)`, degree 11 |
| cbrt | binary32 estimate, one third-order step | 16 parabolas | 8 cubics |

AVX-512 selects a table entry with one permute per eight lanes. AVX2 has no variable
permute of binary64 lanes, so its tables are stored as separate low and high words: two
`VPERMPS` serve eight lanes for a table of eight, and one serves four lanes for four cells.

Two details matter for exactness. `m / (m + 2)` is not odd in rounding and turns -0 into
+0, so tanh works on `abs(x)` and restores the sign. For an odd subnormal `x`, gelu lies a
hair above the tie `x/2`, closer than binary64 can show. A constant of 2^-172 inside the
last fused operation decides it. Every other boundary is much further away.

## Correctness

| Check | Covers | Does not cover |
|---|---|---|
| `make vmath-all`, [archived](../tests/oracle/evidence/vmath-full.json) | **All 4,294,967,296 inputs** of each of the ten kernels against the scalar core, NaN bits included. Zero differences | Other rounding modes, flags, other compilers |
| `make vmath` | The listed inputs, special values, 21 inputs that earlier versions got wrong, and every 1,021st word | It is a sample |
| `make vmath`, [planted defects](../tests/kernels/vmath/defects.py) | Fourteen: a table entry changed by 2^-40 of its value, a wrong constant, a lost NaN. Lists and full comparison both find all | |
| `make vmath-record` | The archive belongs to the current sources | |

**There is no proof.** The comparison rests on the scalar core, and that rests on this:

| Function | Reference of the scalar core, on all 2^32 inputs |
|---|---|
| tanh, cbrt, erf | [Interval arithmetic](math-core-cr.md) with FLINT, and CORE-MATH, which others wrote |
| softplus, gelu | Interval arithmetic only. **No outside implementation confirmed them** |

Those runs compared NaNs by class. The bits of a NaN result are the scalar core's
convention: the operand, made quiet.

**Lists and samples are not enough.** Three versions passed their lists and failed later:

- erf was wrong on 29 of 252,645,135 inputs, every 17th word. Its polynomial had drifted
  between the listed inputs near 1.27. A list with 2^-11 for that range fixed it.
- tanh passed a sample of every 1,021st word and was wrong on 61 of all 2^32.
- log2 passed the same sample and was wrong on 8 inputs next to 1.

So the evidence is the comparison of all inputs, and a change to a table needs a new one.

## Speed

Ryzen 9 9950X, Clang 23.1.5, SLEEF 3.9.0, glibc 2.44. Two sessions on two CPUs, two link
orders and three seeds make twelve cells for each comparison. Ranges cover the medians of
all twelve. The [plan](../benchmarks/vmath-plan.md) was fixed first, and
[a reader](../benchmarks/vmath_evidence.py) checks its decisions on the archived sessions.

4,096 standard normal values, times as fast as the other loop. Below 1 the kernel is slower.

| Function | | ns per value | SLEEF u10 | SLEEF u35 | **libmvec** | glibc scalar |
|---|---|---:|---:|---:|---:|---:|
| tanh, **primary** | AVX2 | *pending* | *pending* | *pending* | *pending* | *pending* |
| | AVX-512 | *pending* | *pending* | *pending* | *pending* | *pending* |
| softplus | AVX2 | *pending* | *pending* | | *pending* | *pending* |
| | AVX-512 | *pending* | *pending* | | *pending* | *pending* |
| cbrt | AVX2 | *pending* | *pending* | *pending* | *pending* | *pending* |
| | AVX-512 | *pending* | *pending* | *pending* | *pending* | *pending* |
| erf | AVX2 | *pending* | *pending* | | *pending* | *pending* |
| | AVX-512 | *pending* | *pending* | | *pending* | *pending* |
| gelu | AVX2 | *pending* | *pending* | | *pending* | *pending* |
| | AVX-512 | *pending* | *pending* | | *pending* | *pending* |

What the other results are worth, on uniform inputs over the working range:

| Function | SLEEF u10 misrounds | SLEEF u35 | libmvec | largest error, SLEEF u10 and libmvec |
|---|---:|---:|---:|---:|
| tanh | *pending* | *pending* | *pending* | *pending* |
| softplus, composed | *pending* | | *pending* | *pending* |
| cbrt | *pending* | *pending* | *pending* | *pending* |
| erf | *pending* | | *pending* | *pending* |
| gelu, composed | *pending* | | *pending* | *pending* |

No library has softplus or gelu, so those rows compose its functions in binary32 and most
of their error comes from that. `1 + erf` cancels for negative `x`. With `erfc` SLEEF's
gelu still misrounds *pending*, but by at most *pending* steps, and the kernel is *pending* times as
fast.

**Losses.** *pending*

**Rejected sessions.** *pending*

## What was dropped

- **exp, exp2, sigmoid and silu** were correct on all inputs and slower than SLEEF u10 on
  both instruction sets. For exp the repository has [`rn8x8`](vector-exp.md).
- **log2** was correct but returned other NaN bits for negative inputs, and gained 7%.
- **log** never became correct. One listed input stayed wrong through every fit. The cause
  was not found.
- A binary32 kernel with a rounding test and a binary64 second path was 11% faster for
  erf and 11% slower for tanh on AVX-512. It was checked on 4,096 inputs only.

## Limits

- Rounding to nearest only, no floating-point flags, and the caller must not flush subnormals.
- One machine and one compiler version were timed. Nothing was timed on Intel or Arm.
- The fit cannot be moved to binary64 functions, whose inputs cannot be listed.
- A changed table counts as wrong until all inputs were compared again.
- On long arrays of normal numbers the repository's [older cbrt](cbrt.md) for AVX-512 is
  faster than this one. It computes subnormal and special lanes one at a time.

## Prior work

| Work | The same | Different |
|---|---|---|
| Intel, [arXiv 2605.15547](https://arxiv.org/abs/2605.15547) | The whole form: binary32 functions in vectors through one binary64 evaluation without a test, with `VREDUCEPD`, `VSCALEFPD` and permutes, for AVX-512 and AVX2. It includes tanh | It has 19 functions, without erf, cbrt, softplus or gelu |
| RLIBM, [arXiv 2104.04043](https://arxiv.org/abs/2104.04043), [2108.06756](https://arxiv.org/abs/2108.06756), [2111.12852](https://arxiv.org/abs/2111.12852) | Coefficients from a linear program over the rounding intervals of the inputs | Scalar code. Its generator uses the interval of every input. Here only the difficult inputs enter, and a separate comparison decides |
| LLVM libc, [mathvec](https://github.com/llvm/llvm-project/tree/main/libc/src/__support/mathvec) | Correct rounding in vectors, tested on all inputs | Vector code for exp, exp2, exp10, sin, cos and log. erf, cbrt and tanh call the scalar function for each lane. The part we read has no softplus or gelu |
| Ziv, a language for correctly rounded libraries, [arXiv 2611.30346](https://arxiv.org/abs/2611.30346) | A correctly rounded gelu, the first that its authors know | Scalar, for binary64 inputs, 383 cycles per call, tested on samples |
| [This repository's AVX-512 core](math-core-cr.md#other-ports) | Correct results for all five functions, 16 lanes | binary32 only, a filter for difficult lanes and scalar calls for them |
| [CORE-MATH](https://core-math.gitlabpages.inria.fr/) | Correct binary32 results | Scalar |

tanh is therefore known in this form. For the other four functions the search found no
correctly rounded vector algorithm outside this repository. It covered papers, LLVM libc,
SLEEF, glibc and CORE-MATH, and not the libraries of GPU vendors. That is not proof that
none exists.

## Path to upstream

1. LLVM libc's mathvec has the interface and calls the scalar function per lane for erf and
   cbrt. Those two kernels could replace that, after a port to its portable vector types.
2. SLEEF could offer them as a more accurate variant.
3. libmvec allows 4 units of error and is faster. These kernels are no replacement there.

Contacting any project needs the maintainer's approval. Nothing has been sent.
