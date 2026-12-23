# Correct rounding beyond 2³² inputs

[Math core](math-core-lean.md) · [Claim register](claim-register.md) · [Run guide](running.md)

The [math core](math-core-lean.md) covers functions of one binary32 argument, which can also be
tested on every input. This page is about functions that cannot: two or three binary32 arguments
(2⁶⁴ or 2⁹⁶ inputs) and one binary64 argument (2⁶⁴ inputs). For these a proof is the only evidence
that covers the whole domain.

## What a theorem says

[`Nearest f v m`](../real/AsIfReal/Math64/Nearest.lean) says that the code `m` is the rounding of
the real number `v ≥ 0` to the format `f`: to nearest, ties to even, with gradual underflow and
overflow to infinity. `Nearest.unique` proves that there is one such code, `exists_nearest` that every
`v ≥ 0` has one, and `Nearest.closest` that no finite number of the format is closer to `v` than a
finite result. `Rounds` adds the sign. For binary32, `nearest32_iff` proves that this is the
definition that the 100 functions of the math core use.

## Functions

| Function | Inputs | Theorems |
| --- | --- | --- |
| `fmaf` | three binary32 | [`fmaf_correct`, `fmaf_zero`, `fmaf_special`, `fmaf_eq_fused`](../real/AsIfReal/Math64/Fmaf.lean) |
| `fmodf` | two binary32 | [`fmodf_correct`, `fmodf_special`](../real/AsIfReal/Math64/Fmodf.lean) |
| `hypotf` | two binary32 | [`hypotf_correct`, `hypotf_special`](../real/AsIfReal/Math64/Hypotf.lean) |
| `powf` | two binary32 | [`powf_correct`, `powf_negative`, `powf_special`](../real/AsIfReal/Math64/Powf.lean) |
| `atan2f` | two binary32 | [`atan2f_correct`, `atan2f_pairs`, `atan2f_axis`, `atan2f_vertical`, `atan2f_diagonal`, `atan2f_nan`](../real/AsIfReal/Math64/Atan2f.lean) |
| `cbrt` | binary64 | [`cbrt_correct`, `cbrt_every`](../real/AsIfReal/Math64/Cbrt.lean) |
| `1/sqrt(x)` | binary64 | [`rsqrt_correct`, `rsqrt_every`](../real/AsIfReal/Math64/Rsqrt.lean) |
| `exp` | binary64 | [`exp_correct`, `exp_special`](../real/AsIfReal/Math64/Exp.lean) |
| `exp2` | binary64 | [`exp2_correct`, `exp2_special`](../real/AsIfReal/Math64/Exp2.lean) |
| `log` | binary64 | [`log_correct`, `log_every`](../real/AsIfReal/Math64/Log.lean) |
| `log2` | binary64 | [`log2_correct`, `log2_every`](../real/AsIfReal/Math64/Log2.lean) |
| `sin(πx)`, `cos(πx)` | binary64 | [`sinpi_correct`, `cospi_correct`, `sinpi_special`, `cospi_special`](../real/AsIfReal/Math64/Sinpi.lean) |
| `sin` | binary64 | [`sin_correct`, `sin_zeros`, `sin_special`](../real/AsIfReal/Math64/Sin.lean) |
| `cos` | binary64 | [`cos_correct`, `cos_zeros`, `cos_special`](../real/AsIfReal/Math64/Cos.lean) |

A theorem named `…_every` splits all words into cases and gives the result in each. The first three
theorems about `fmaf` cover all triples, and `fmaf_eq_fused` says that it equals the exact operation
which the other proofs of this project use for a hardware FMA.

`fmaf` adds the exact binary64 product and `z` with TwoSum, moves an inexact sum to its odd neighbor,
and rounds once to binary32. An odd neighbor is never a midpoint of binary32, so this last rounding is
the rounding of the exact sum.

`fmodf` is exact: the result is `x - y * trunc(x/y)` without any rounding, computed with integers.

`hypotf` computes `sqrt(x*x + y*y)` in binary64. The squares are exact there, and the sum and the root
keep the order of their arguments. So the root lies on the correct side of every midpoint of binary32
or is that midpoint. Only then the exact sum decides.

`powf` computes `e^(y ln|x|)` in binary64 with an error below 2⁻⁴² of the result, and rounds both ends
of that interval. If they differ, it first tests with integers whether `x^y` is exactly the midpoint,
which happens (`tie_iff` proves the test right in both directions), and else compares logarithms of
growing precision. `powf_correct` is about `x > 0`, `powf_negative` about `x < 0` with an integer `y`,
and `powf_special` gives the result for every other pair.

`atan2f` rounds the argument of the complex number `x + iy`. The fast path has a proved error in
binary64. A tiny angle is just below the quotient `y/x`, and two 24-bit numbers cannot have a quotient
close to a midpoint without being one, which decides these. The rest goes to `trig_side.h`.
`atan2f_pairs` says that the cases of the other theorems cover all pairs. `y = -0` with `x < 0` gives
the rounded `-π`, where the argument of the complex number is `+π`.

`cbrt` and `rsqrt` guess the significand with a few binary64 operations. An exact comparison of
integers then accepts the guess, or a search bit by bit replaces it. So their proofs need nothing
about the guess, and a poor one costs only time.

`exp` and `exp2` compute the result as a pair of doubles with a proved error and round both ends of
the interval around it. If they differ, the result is one of two neighbors, and an exact comparison
with the midpoint between them decides (`ln_side.h`). `e^x` is never a midpoint, and `2^x` only for
`x = -1075`, which is taken out first. So this comparison ends for every other `x`.

`log` and `log2` work the same way, from `ln(x)` as a pair of doubles that keeps its relative error
next to `x = 1`. The powers of two are the only binary64 numbers with a rational `log2`, and give it
exactly.

`sinpi` and `cospi` split off the half turns exactly. The rest goes through the sine core, and an
exact comparison decides what its rounding step leaves open. The only dyadic values of `sin(πx)` for
a dyadic `x` are 0 and ±1 (`irrational_sin_pi_mul`), so this comparison ends. An integer `x` gives a
zero with the sign of `x` in `sinpi`, and half of an odd integer gives `+0` in `cospi`.

`sin` and `cos` do the same after a reduction by quarter turns with 192 bits of `2/π`, chosen by the
exponent of `x`. `x` is never very close to a multiple of a quarter turn: for each of the 1,051
exponents the kernel runs Euclid's algorithm to bound the distance (`separation`). So the reduced
angle has a small relative error for every `x` from 2⁻²⁷ up to the largest one. `sin x` and `cos x`
are irrational for `x ≠ 0`, so the exact comparison ends.

## From C to Lean

The functions are in [`kernels/math64`](../kernels/math64/base.h).
[`lean_core64.py`](../tests/oracle/lean_core64.py) translates each header to a module in
`AsIf/Math64/Source`, over the operations in [`C.lean`](../AsIf/Math64/C.lean). It stops at any
construct that it does not know. The translation is trusted, and guarded as for the math core:

- `make oracle-lean-source64` fails if a tracked module differs from its header.
- `make oracle-lean-defined64` fails if the conditions in `AsIf/Math64/Defined`, under which C defines
  every operation of a function, differ from those of its header.
  [`lean_defined64.py`](../tests/oracle/lean_defined64.py) writes them. That its list of undefined
  operations is complete is trusted.
- `make oracle-lean-core64` compares 27 operations and every function with the compiled C code. This
  is a sample.
- The Lean form of a counted loop binds the name `k`. The translator refuses a C variable of that
  name inside a loop, which it once hid without an error.

A loop without a fixed number of steps takes a number `fuel` in Lean, and its function returns an
`Option`. The theorem about such a function proves that some number of steps suffices for the input,
and that every larger one gives the same result. So the loop ends. A slow path doubles its precision
until it can decide, and no useful bound on that precision is proved. The model has unbounded memory:
a number of limbs (`asif_m64_size`) is a natural number in Lean. In C it is `size_t`, and the program
stops when an allocation fails or before a size overflows.

## Shared parts

| Module | Contents |
| --- | --- |
| [`Float64/Lane`](../AsIf/Float64/Lane.lean), [`Ops`](../AsIf/Float64/Ops.lean) | Binary64 operations on words, each as one rounding of the exact result; TwoSum, FastTwoSum and TwoProd without error |
| [`Math64/Nearest`](../real/AsIfReal/Math64/Nearest.lean) | Correct rounding of real numbers, its monotonicity, and the rounding test `Nearest.between` |
| [`limbs.h`](../kernels/math64/limbs.h), [`Math64/Limbs`](../AsIf/Math64/Limbs.lean) | Arithmetic on numbers of any length: product, sum, difference, shift and quotient by one limb, each proved for every length |
| [`wide.h`](../kernels/math64/wide.h), [`Math64/Wide`](../AsIf/Math64/Wide.lean), [`Normal`](../real/AsIfReal/Math64/Normal.lean) | Products of more than 128 bits, the significand of any finite word, a search bit by bit, and rounding from an integer significand |
| [`round.h`](../kernels/math64/round.h), [`Math64/Round`](../real/AsIfReal/Math64/Round.lean) | From an interval around the result to the result: `nearest_cases` returns it, or leaves one midpoint to compare with |
| [`Math64/Rounded`](../real/AsIfReal/Math64/Rounded.lean), [`Ops`](../real/AsIfReal/Math64/Ops.lean), [`Convert`](../real/AsIfReal/Math64/Convert.lean), [`Exact`](../real/AsIfReal/Math64/Exact.lean) | Each binary64 operation and conversion as a rounding of a real number, with its error, the cases without error, and the exact pairs of TwoSum, FastTwoSum and TwoProd |
| [`Math64/DoubleDouble`](../real/AsIfReal/Math64/DoubleDouble.lean) | Sums and products of double-doubles, with absolute errors for all operands and relative errors where the high words do not cancel |
| [`ln_side.h`](../kernels/math64/ln_side.h), [`Math64/LnSide`](../real/AsIfReal/Math64/LnSide.lean) | Whether `b^y` is above or below `z`, for `b` a dyadic number or `e`, with logarithms of growing precision. It is the slow path of `exp`, `log` and `pow` |
| [`trig_side.h`](../kernels/math64/trig_side.h), [`Math64/TrigSide`](../real/AsIfReal/Math64/TrigSide.lean) | Whether a value of `sin`, `cos`, `sin(πx)`, `cos(πx)` or `atan2` is above or below a number, with series of growing precision. It is the slow path of these functions, for arguments of any size |
| [`Math64/Round32`](../real/AsIfReal/Math64/Round32.lean) | A binary32 result from a binary64 number with a relative error: if both ends of its interval convert to the same word, that is the result, and else they are neighbors around it |
| [`powf_near.h`](../kernels/math64/powf_near.h), [`Math64/PowfNear`](../real/AsIfReal/Math64/PowfNear.lean) | The slow path of `powf` between two neighbors, with an exact test for ties |
| [`power_round.h`](../kernels/math64/power_round.h), [`Math64/PowerRound`](../real/AsIfReal/Math64/PowerRound.lean) | The last step of `exp` and `exp2`: from the pair to the result, with the exact comparison where it is needed |
| [`exp_core.h`](../kernels/math64/exp_core.h), [`Math64/ExpCore`](../real/AsIfReal/Math64/ExpCore.lean) | `2^(j/128) * exp(r)` as a pair of doubles, with an error below 17/2⁷⁴ of `2^(j/128)` |
| [`log_core.h`](../kernels/math64/log_core.h), [`Math64/LogCore`](../real/AsIfReal/Math64/LogCore.lean) | `ln(x)` as a pair of doubles, with an error of at most 2⁻⁷² and of at most 2⁻⁶⁵ of the result |
| [`Float64/Program`](../AsIf/Float64/Program.lean), [`Example`](../AsIf/Float64/Example.lean), [`Math64/Program`](../real/AsIfReal/Math64/Program.lean) | A checker for straight-line binary64 code: the kernel computes a bound for the error of every result, also for double-doubles and for each row of a table. The example shows that it refuses a bound that is too small, a dropped error word and a wrong constant |
| [`trig_core.h`](../kernels/math64/trig_core.h), [`Math64/SineCore`](../real/AsIfReal/Math64/SineCore.lean), [`SineRound`](../real/AsIfReal/Math64/SineRound.lean), [`SineClose`](../real/AsIfReal/Math64/SineClose.lean) | The sine of an angle in the first quarter turn as a pair of doubles, with a relative error below 2⁻⁶⁶, and its rounding |
| [`trig_turn.h`](../kernels/math64/trig_turn.h), [`Math64/Turn`](../real/AsIfReal/Math64/Turn.lean) | The exact split into half turns and the steps of `sinpi` and `cospi` |
| [`trig_reduce.h`](../kernels/math64/trig_reduce.h), [`Math64/TrigReduce`](../real/AsIfReal/Math64/TrigReduce.lean) | A number from 2⁻²⁷ up to the largest one modulo a quarter turn, with an error below 2⁻⁷² of the angle. `separation` proves how close a binary64 number can come to a multiple of a quarter turn |
| [`log_round.h`](../kernels/math64/log_round.h), [`Math64/LogRound`](../real/AsIfReal/Math64/LogRound.lean) | The last step of `log` and `log2` |
| [`Math64/Near`](../real/AsIfReal/Math64/Near.lean) | Error chains of plain binary64 operations: a word near a real number, through sums, products and FMA |
| [`Math64/Irrational`](../real/AsIfReal/Math64/Irrational.lean) | Where `exp`, `log`, `sin`, `cos`, `tan`, `arctan`, `2^x`, `log2` and `x^y` take dyadic values. Everywhere else a result is never a midpoint, so a slow path that doubles its precision ends |

## Tests

`make oracle-math64` compares each compiled function with MPFR on the edges of the formats, on random
words and on inputs near a midpoint. `make oracle-math64-defects` plants the defects that each test
file lists and fails if one survives.

`make oracle-math64-sanitize` runs the same tests with the sanitizers of Clang, which stop at an
operation that C leaves undefined and at a wrong use of memory. It also plants such operations and
fails if one is not reported, and it lists the code that no test ran.

[`core_math64.py`](../tests/oracle/core_math64.py) compares the functions with
[CORE-MATH](https://core-math.gitlabpages.inria.fr/), a correctly rounded library that this repository
does not include, on 10⁹ random inputs each and on the hard inputs that CORE-MATH lists. The
[log](../tests/oracle/evidence/core-math64.txt) has the run for all functions except `fmaf` and
`fmodf`, which CORE-MATH does not have. There is no mismatch.

## Limits

- The translation from C to Lean, the compiler and its flags are trusted.
- The Lean operations give a value where C leaves the behavior undefined: signed overflow, a shift by
  the width or more, a conversion to `int` out of range, `clzll(0)` and an index outside a table. For
  `fmaf`, `fmodf`, `hypotf`, `cbrt` and `rsqrt` [`Definedness`](../AsIf/Math64/Definedness.lean)
  proves that this never happens. For the other ten there is no such theorem, and the sanitizers find
  no case on a sample. Annex F of C is assumed: a division by zero and a conversion to `float` out of
  range give an infinity.
- Rounding is to nearest even with gradual underflow, and the caller must not change this. Otherwise
  results are wrong, and some functions read outside a table. With `FE_UPWARD`, `sinpi` of
  `0x3ff54c44c79f1fe9` uses the index 343 of 257. If subnormal numbers are flushed to zero, `powf` of
  `0x0029ab40` and `0x4224ecd6` uses the index 524160 of 128. Exception flags and `errno` are not
  covered.
- Without `-ffp-contract=off` the compiler may fuse more operations than the proofs are about, and
  nothing in the headers detects that.
- The slow paths stop the program if they get no memory. The Lean functions always return.
- A NaN result is one fixed word in the model. C may return another NaN.
- A signaling NaN counts as a quiet one. So `hypotf` of it and an infinity is infinity, and
  `powf(1, y)` and `powf(x, 0)` are 1 for it too. C leaves these cases open, and CORE-MATH returns a
  NaN there.
