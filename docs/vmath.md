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

**Result.** On 4,096 normal values tanh runs 2.64–2.65 times as fast as SLEEF's 1.0 ulp
function with AVX2 and 2.57–2.58 times with AVX-512. **glibc's libmvec is faster still**: against it
tanh reaches 0.74–0.75 and 0.49–0.51 of the speed. On uniform inputs libmvec rounds 6% of the
results of tanh wrongly with AVX2 and 33% with AVX-512, SLEEF 0.08% and these kernels none.
The tanh speedup does not extend to every function. On the same normal
workload GELU reached 0.78 of the speed of the binary32 SLEEF composition
on AVX2 and 0.98–1.01 on AVX-512. The [full comparison](#correctness)
used the scalar core as reference for all ten vector kernels.

Nothing in the method is new. Only its use for erf, cbrt, softplus and gelu was not found
elsewhere. This repository already had [correct vector
versions](math-core-cr.md#other-ports) of all five for AVX-512, which call scalar code for
difficult lanes. On normal numbers those are 15 to 31 times, and for cbrt 1.11 times as slow as these, in the sessions below.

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
| [Full sweep](../tests/kernels/vmath/record.py), [archive](../tests/oracle/evidence/vmath-full.json) | **All 4,294,967,296 inputs** of each of the ten kernels against the scalar core, NaN bits included. Zero differences | Other rounding modes, flags, other compilers |
| `make vmath` | The [lists](../tests/kernels/vmath/lists.py), 26 special words, 21 regressions, one more input that defeats the `erfc` composition, and every 1,021st word | It is a sample |
| `make vmath`, [planted defects](../tests/kernels/vmath/defects.py) | Sixteen across both targets, including a changed coefficient, a lost NaN and a lane with another lane's cell | The default uses lists. A full mutation sweep takes `--all THREADS` |
| `make vmath-record` | Checks the ten result lines, commands, thread counts and source hashes | Does not execute the kernels |

The [driver](../tests/kernels/vmath/check.c) assigns consecutive words to
consecutive lanes. Worker `t` owns chunks `t, t + threads, …` of 65,536
words each. For each comparison it checks the index and the actual input
word against the next position in that sequence. It counts the comparison
only after checking the result. Each worker can therefore cover only a
prefix of its own disjoint sequence. The sum reaches the domain size only
when every prefix is complete. Padding in a partial vector earns no credit.
The full sweep tests one lane position per word. It cannot establish
independence from neighbouring lanes.

The older driver credited the size of each assigned chunk. It could miss
a skipped comparison. The [coverage controls](../tests/kernels/vmath/lane_controls.py)
use two full chunks and five additional inputs. They skip one inner lane,
end a worker early, omit the final active lane and substitute a duplicate
batch without changing the count. Each control requires the specific
coverage error on both vector widths.

Run the controls and renew the archive on a Linux host supporting
`x86-64-v4`. Choose the thread count for the host.

```sh
python3 -BO tests/kernels/vmath/lane_controls.py
python3 -BO tests/kernels/vmath/record.py --sweep 32
```

The [shared writer](../tests/oracle/sweep_record.py) builds a separate scalar object and both vector drivers in a
private copy of the inputs. It records the base Git revision, exact source
hashes including the writer, compiler, CPU, commands, worker counts and
lane widths. The hashes identify any local changes relative to that base.
Only a complete clean run with unchanged sources can replace the archive.
`make vmath-all` also runs both full sweeps. It leaves the archive alone,
and the writer no longer accepts a detached log.

**The kernels have no proof.** The comparison rests on the scalar core, whose results are
[proved correctly rounded in Lean](math-core-lean.md) for these five functions. That proof
is about definitions translated from the C source, so the translation and the compiler are
trusted. Before it, the scalar core was compared with this:

| Function | Reference of the scalar core, on all 2^32 inputs |
|---|---|
| tanh, cbrt, erf | [Interval arithmetic](math-core-cr.md) with FLINT, and CORE-MATH, which others wrote |
| softplus, gelu | Interval arithmetic only. **No outside implementation confirmed them** |

Those runs compared NaNs by class. The bits of a NaN result are the scalar core's
convention: the operand, made quiet.

**Lists and samples are not enough.** Three versions passed their lists and failed later:

- erf was wrong on a few inputs when every 17th word was compared. Its polynomial had drifted
  between the listed inputs near 1.27. A list with 2^-11 for that range fixed it.
- tanh passed a sample of every 1,021st word and was wrong on a few of all 2^32.
- log2 passed the same sample and was wrong on a few inputs next to 1.

So the evidence is the comparison of all inputs, and a change to a table needs a new one.

## Speed

Ryzen 9 9950X, Clang 23.1.5, SLEEF 3.9.0, glibc 2.44. Two sessions on two CPUs, two link
orders and three seeds make twelve cells for each comparison. Ranges cover the medians of
all twelve. The [plan](../benchmarks/vmath-plan.md) was fixed first, and
[a reader](../benchmarks/vmath_evidence.py) checks its decisions on the archived sessions.
The [driver](../benchmarks/vmath.py) checks each arm against its own
initial output, then gives the timing harness the scalar reference
bytes. To compare accuracy use the manifest's `differences` field.
Equal harness hashes alone say nothing about errors in the libraries.

4,096 standard normal values, times as fast as the other loop. Below 1 the kernel is slower.

| Function | | ns per value | SLEEF u10 | SLEEF u35 | **libmvec** | glibc scalar |
|---|---|---:|---:|---:|---:|---:|
| tanh, **primary** | AVX2 | 0.531–0.546 | 2.64–2.65 | 0.82 | **0.74–0.75** | 4.26–4.28 |
| | AVX-512 | 0.280–0.293 | 2.57–2.58 | 0.79 | **0.49–0.51** | 8.08–8.11 |
| softplus | AVX2 | 0.905–0.924 | 1.73 | | **0.81** | 4.64–4.66 |
| | AVX-512 | 0.501–0.517 | 1.52–1.53 | | **0.78–0.79** | 8.37–8.42 |
| cbrt | AVX2 | 0.593–0.607 | 2.30 | 0.97–0.98 | **0.99** | 4.11–4.23 |
| | AVX-512 | 0.227–0.239 | 3.03–3.04 | 2.45–2.46 | **0.50–0.54** | 10.71–11.02 |
| erf | AVX2 | 0.961–0.990 | 1.13–1.15 | | **0.28–0.29** | 2.48–2.53 |
| | AVX-512 | 0.340–0.354 | 1.68–1.72 | | **0.79** | 7.01–7.10 |
| gelu | AVX2 | 1.343–1.381 | 0.78 | | **0.25** | 4.18–4.27 |
| | AVX-512 | 0.526–0.548 | 0.98–1.01 | | **0.58** | 10.67–10.83 |

What the other results are worth, on uniform inputs over the working range:

| Function | SLEEF u10 misrounds | SLEEF u35 | libmvec | largest error, SLEEF u10 and libmvec |
|---|---:|---:|---:|---:|
| tanh | 0.08% | 7.9% | 6.0% (AVX2), 33.1% (AVX-512) | 1 and 1 |
| softplus, composed | 14.2% | | 29.1% | 1 and 3 |
| cbrt | 0% | 18.7% | 63.0% (AVX2), 33.2% (AVX-512) | 0 and 3 |
| erf | 3.0% | | 23.5% (AVX2), 59.9% (AVX-512) | 1 and 4 |
| gelu, composed | 53.6% | | 54.8% (AVX2), 59.6% (AVX-512) | 645,219 and 2,487,883 |

The softplus and gelu comparisons compose each library's functions in
binary32. `1 + erf` cancels for negative `x`. With `erfc` SLEEF's
gelu still misrounds 47.5%, but by at most 19 steps, and the kernel is 2.32–2.33 (AVX2) and 3.01–3.02 (AVX-512) times as
fast.

**Losses.** A comparison is lost if any of its twelve medians is below 0.95. The plan names all of
the 105 lost ones among 369:

- 76 of 90 against libmvec, down to 0.25. The others are cbrt with AVX2,
  tanh and softplus on `special` inputs, and softplus in rows of 16 with AVX-512.
- 17 against SLEEF's 3.5 ulp functions: tanh, 0.76 to 0.85, and cbrt in rows of 16 with AVX2, 0.90.
- 7 against SLEEF u10, all of them gelu with AVX2, 0.74 to 0.86, where `1 + erf` is the shorter
  formula. gelu gains there only on wider inputs.
- 4 against the older core, for `subnormal` and `special` inputs, down to 0.36.
- 1 against scalar glibc, gelu with AVX2 on subnormal inputs, 0.86.

In four comparisons, all on subnormal inputs, a library's own time moved by more than 1.25 times
between cells.

**Rejected sessions.** None. Both sessions were accepted at the first try, at revision `e0c19173`.

## What was dropped

- **exp, exp2, sigmoid and silu** were correct on all inputs and slower than SLEEF u10 on
  both instruction sets. For exp the repository has [`rn8x8`](vector-exp.md).
- **log2** was correct but returned other NaN bits for negative inputs, and gained little.
- **log** never became correct. One listed input stayed wrong through every fit. The cause
  was not found.
- A binary32 kernel with a rounding test and a binary64 second path was noticeably faster for
  erf and as much slower for tanh on AVX-512. It was checked on 4,096 inputs only.

## Limits

- Rounding to nearest only, no floating-point flags, and the caller must not flush subnormals.
- One machine and one compiler version were timed. Nothing was timed on Intel or Arm.
- The fit cannot be moved to binary64 functions, whose inputs cannot be listed.
- A changed table counts as wrong until all inputs were compared again.
- In an exploratory run the repository's [older cbrt](cbrt.md) for AVX-512 was faster than this
  one on long arrays of normal numbers. It computes subnormal and special lanes one at a time.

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
