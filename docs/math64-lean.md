# Correct rounding beyond 2³² inputs

[Math core](math-core-lean.md) · [Claim register](claim-register.md) · [Run guide](running.md)

The [math core](math-core-lean.md) covers functions of one binary32 argument, which can also be
tested on every input. This page is about functions that cannot: two or three binary32 arguments
(2⁶⁴ or 2⁹⁶ inputs), and one, two or three binary64 arguments (2⁶⁴ to 2¹⁹² inputs). For these a proof
is the only evidence that covers the whole domain. The binary64 functions are 28 of one argument, and
`fma`, `fmod`, `hypot`, `atan2` and `pow`. The other functions of C23, such as `erf`, `tgamma`,
`exp2m1`, `log2p1`, `atan2pi` and `rootn`, have no proved binary64 version here.

## What a theorem says

[`Nearest f v m`](../real/AsIfReal/Math64/Nearest.lean) says that the code `m` is the rounding of
the real number `v ≥ 0` to the format `f`: to nearest, ties to even, with gradual underflow and
overflow to infinity. `Nearest.unique` proves that there is one such code, `exists_nearest` that every
`v ≥ 0` has one, and `Nearest.closest` that no finite number of the format is closer to `v` than a
finite result. `Rounds` adds the sign. For binary32, `nearest32_iff` proves that this is the
definition that the 100 functions of the math core use. For binary64, `nearest64_iff_ieee` and
`rounds64_iff_ieee` prove that it is roundTiesToEven of IEEE 754, which
[`Ieee.Rule`](../real/AsIfReal/Math64/Ieee.lean) states from the fields of a word and from distances.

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
| `tan` | binary64 | [`tan_correct`, `tan_zeros`, `tan_special`](../real/AsIfReal/Math64/Tan.lean) |
| `tan(πx)` | binary64 | [`tanpi_correct`, `tanpi_zeros`, `tanpi_poles`, `tanpi_special`](../real/AsIfReal/Math64/Tanpi.lean) |
| `expm1` | binary64 | [`expm1_correct`, `expm1_every`](../real/AsIfReal/Math64/Expm1.lean) |
| `exp10` | binary64 | [`exp10_correct`, `exp10_special`](../real/AsIfReal/Math64/Exp10.lean) |
| `log1p` | binary64 | [`log1p_correct`, `log1p_every`](../real/AsIfReal/Math64/Log1p.lean) |
| `log10` | binary64 | [`log10_correct`, `log10_every`](../real/AsIfReal/Math64/Log10.lean) |
| `asin`, `acos` | binary64 | [`asin_correct`, `asin_zeros`, `asin_special`](../real/AsIfReal/Math64/Asin.lean), [`acos_correct`, `acos_one`, `acos_special`](../real/AsIfReal/Math64/Acos.lean) |
| `atan` | binary64 | [`atan_correct`, `atan_zeros`, `atan_special`](../real/AsIfReal/Math64/Atan.lean) |
| `asin(x)/π`, `acos(x)/π` | binary64 | [`asinpi_correct`, `asinpi_every`](../real/AsIfReal/Math64/Asinpi.lean), [`acospi_correct`, `acospi_every`](../real/AsIfReal/Math64/Acospi.lean) |
| `atan(x)/π` | binary64 | [`atanpi_correct`, `atanpi_every`](../real/AsIfReal/Math64/Atanpi.lean) |
| `sinh`, `cosh` | binary64 | [`sinh_correct`, `sinh_every`](../real/AsIfReal/Math64/Sinh.lean), [`cosh_correct`, `cosh_every`](../real/AsIfReal/Math64/Cosh.lean) |
| `tanh` | binary64 | [`tanh_correct`, `tanh_every`](../real/AsIfReal/Math64/Tanh.lean) |
| `asinh` | binary64 | [`asinh_correct`, `asinh_zeros`, `asinh_special`](../real/AsIfReal/Math64/Asinh.lean) |
| `acosh` | binary64 | [`acosh_correct`, `acosh_special`](../real/AsIfReal/Math64/Acosh.lean) |
| `atanh` | binary64 | [`atanh_correct`, `atanh_zeros`, `atanh_special`](../real/AsIfReal/Math64/Atanh.lean) |
| `fma` | three binary64 | [`fma_eq_fused`, `fma_correct`, `fma_zero`, `fma_special`](../real/AsIfReal/Math64/Fma.lean) |
| `fmod` | two binary64 | [`fmod_correct`, `fmod_special`](../real/AsIfReal/Math64/Fmod.lean) |
| `hypot` | two binary64 | [`hypot_correct`, `hypot_zero`, `hypot_special`](../real/AsIfReal/Math64/Hypot.lean) |
| `pow` | two binary64 | [`pow_correct`, `pow_negative`, `pow_special`](../real/AsIfReal/Math64/Pow.lean) |
| `atan2` | two binary64 | [`atan2_correct`, `atan2_pairs`, `atan2_axis`, `atan2_vertical`, `atan2_diagonal`, `atan2_nan`](../real/AsIfReal/Math64/Atan2.lean) |

Two files put these theorems together. [`Total`](../real/AsIfReal/Math64/Total.lean) and
[`TotalPairs`](../real/AsIfReal/Math64/TotalPairs.lean) state the result of each function for all
words as one chain of cases, so no input is left out.

A theorem named `…_every` splits all words into cases and gives the result in each. The first three
theorems about `fmaf` cover all triples, and `fmaf_eq_fused` says that it equals the exact operation
which the other proofs of this project use for a hardware FMA.

On finite triples `fmaf` rounds the exact real product plus the addend once. An exact zero
is negative only when the product and the addend both have negative sign bits. Zero times
infinity and an infinite product plus the opposite infinity give NaN. The same rules apply
to `fma`. On its finite path, `fmaf` adds the exact binary64 product and `z` with TwoSum,
moves an inexact sum to its odd neighbor,
and rounds once to binary32. An odd neighbor is never a midpoint of binary32, so this last rounding is
the rounding of the exact sum.

For finite inputs with `y ≠ 0`, `fmodf` computes `x - y * trunc(x/y)` exactly with integers.
A zero remainder keeps the sign of `x`. A zero divisor gives NaN and an infinite divisor
leaves a finite dividend unchanged.

For `hypotf` an infinity takes priority even when the other argument is NaN. For finite inputs
it computes `sqrt(x*x + y*y)` in binary64. The squares are exact there, and the sum and the root
keep the order of their arguments. So the root lies on the correct side of every midpoint of binary32
or is that midpoint. Only then the exact sum decides.

`powf` computes `e^(y ln|x|)` in binary64 with an error below 2⁻⁴² of the result, and rounds both ends
of that interval. If they differ, it first tests with integers whether `x^y` is exactly the midpoint,
which happens (`tie_iff` proves the test right in both directions), and else compares logarithms of
growing precision. For finite inputs, `powf_correct` treats `x > 0` and `powf_negative`
treats `x < 0` with an integer `y`. A negative finite base with a finite nonintegral exponent
gives NaN. `powf_special` gives the remaining rules, including 1 for a NaN base raised to zero.

For finite nonzero `x` and `y`, `atan2f` rounds the argument of the complex number `x + iy`.
Signed axes, the origin and nonfinite inputs have separate cases in both precisions.
The fast path has a proved error in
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

On positive finite inputs `log` and `log2` work the same way, from `ln(x)` as a pair of doubles that keeps its relative error
next to `x = 1`. The powers of two are the only binary64 numbers with a rational `log2`, and give it
exactly. Both zeros give −∞ and negative inputs give NaN.

`sinpi` and `cospi` split off the half turns exactly. The rest goes through the sine core, and an
exact comparison decides what its rounding step leaves open. The only dyadic values of `sin(πx)` for
a dyadic `x` are 0 and ±1 (`irrational_sin_pi_mul`), so this comparison ends. An integer `x` gives a
zero with the sign of `x` in `sinpi`, and half of an odd integer gives `+0` in `cospi`.

`sin` and `cos` do the same after a reduction by quarter turns with 192 bits of `2/π`, chosen by the
exponent of `x`. `x` is never very close to a multiple of a quarter turn: the kernel bounds the
distance for each of the 1,051 exponents, for all but 27 of them with Euclid's algorithm
(`separation`). So the reduced angle has a small relative error for every `x` from 2⁻²⁷ up to the
largest one. `sin x` and `cos x` are irrational for `x ≠ 0`, so the exact comparison ends.

`tan` and `tan(πx)` divide the sine by the cosine of the same reduced angle, which is not close to
either end of the quarter turn. The exact step compares `sin t` with `y cos t`, so it never divides.
`tan x` is irrational for a dyadic `x ≠ 0`, and `tan(πx)` for a dyadic `x` that is no multiple of 1/4.
At an integer, `tanpi` gives a zero with the sign of the input reversed for odd integers
and preserved for even ones. At `k + ½` it gives +∞ for even `k` and −∞ for odd `k`.

`exp10` and `log10` work as `exp` and `log`. `10^x` is a midpoint only for `x = 23`, which is taken
out first, so the exact comparison decides every other case. The powers of ten that are doubles are
the only ones with a rational `log10`.

`expm1` computes `e^x - 1` as a pair of doubles that keeps its relative error next to `x = 0`. `sinh`
and `tanh` are quotients and sums of this pair without a cancellation.
After the tiny and overflow cases, [`cosh`](../kernels/math64/cosh.h) uses the average of
`exp(a)` and its reciprocal for `a = abs(x) < 40` and `asif_m64_exp_far(a, 1)` above that range.
One [exact step](../kernels/math64/hyper_side.h) serves all four. With `e^t = 2^k e^r` it
compares two sums of positive terms. The same step decides `log1p`, `asinh`, `acosh` and `atanh`, whose inverse functions
are the first four: `asinh x > y` if and only if `x > sinh y`. Their fast paths take the logarithm of
a pair of doubles (`log_dd.h`), and a series next to zero. The real formulas for `log1p`,
`acosh` and `atanh` apply on `x > −1`, `x ≥ 1` and `−1 < x < 1` respectively. At −1
`log1p` gives −∞ and at ±1 `atanh` gives the corresponding infinity.

`atan`, `asin`, `acos` and `atan2` are the angle of a point, for example of `(√(1 - x²), x)` for
`asin x`. A table of 129 angles and a series give it as a pair of doubles. The exact steps are those
of the direct functions: `asin x > y` if and only if `x > sin y`, for `y` from `-π/2` to `π/2`. The
functions in half turns multiply the pair by `1/π`. `atan2` treats a tiny angle as `atan2f` does: it
is just below the quotient `y/x`, and an integer division gives the side of every midpoint.

`fma`, `fmod` and `hypot` are the functions `fmaf`, `fmodf` and `hypotf` for binary64. No larger format
is there to hold their exact steps, so they use integers of up to 128 bits. The proof of `hypot`
assumes nothing about the guess of the root.

`pow` computes `y ln|x|` with 11 more bits than `log`, and its exponential. The result has an error
below 2⁻⁶⁶ of it, which rarely leaves the rounding open. Then `pow_near.h` tests with integers
whether `x^y` is exactly the midpoint, and else compares logarithms of growing precision.
`pow_correct`, `pow_negative` and `pow_special` divide the pairs as the theorems about `powf` do.

## From C to Lean

The functions are in [`kernels/math64`](../kernels/math64/base.h).
[`lean_core64.py`](../tests/oracle/lean_core64.py) translates each header to a module in
`AsIf/Math64/Source`, over the operations in [`C.lean`](../AsIf/Math64/C.lean). It stops at any
construct that it does not know. The translation is trusted, and guarded as for the math core:

- `make oracle-lean-source64` regenerates the Lean modules and checks the tracked copies.
- `make oracle-lean-defined64` does the same for the conditions generated by
  [`lean_defined64.py`](../tests/oracle/lean_defined64.py). The
  [audit](../real/Audit.lean) requires an unconditional `…_is_defined` theorem
  of the expected type for each public function it finds in `AsIf/Math64/Source`.
  Deleting a translation and its proof together could escape that audit. Compare the
  [38 entry points](../tests/cross/ptx64_functions.inc) with `Total` and `TotalPairs`
  when checking coverage.
- `make oracle-lean-core64` compares 27 operations and 38 functions
  with compiled C on [4,570 triples](../tests/oracle/lean_core64_run.py).
  The driver checks the names and signatures against the headers. The
  sample includes binary32 rounding midpoints of both signs, their
  binary64 neighbors and `-2147483648.5`, whose integer part still
  fits in a signed 32-bit result.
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
| [`ln_side.h`](../kernels/math64/ln_side.h), [`Math64/LnSide`](../real/AsIfReal/Math64/LnSide.lean) | Whether `b^y` is above or below `z`, for `b` a dyadic number or `e`, with logarithms of growing precision. It is the slow path of the functions `exp…`, `log…` and `pow…` |
| [`trig_side.h`](../kernels/math64/trig_side.h), [`Math64/TrigSide`](../real/AsIfReal/Math64/TrigSide.lean) | Whether a value of `sin`, `cos`, `sin(πx)`, `cos(πx)` or `atan2` is above or below a number, with series of growing precision. It is the slow path of these functions, for arguments of any size, and of `asin`, `acos` and `atan` |
| [`Math64/Round32`](../real/AsIfReal/Math64/Round32.lean) | A binary32 result from a binary64 number with a relative error: if both ends of its interval convert to the same word, that is the result, and else they are neighbors around it |
| [`powf_near.h`](../kernels/math64/powf_near.h), [`Math64/PowfNear`](../real/AsIfReal/Math64/PowfNear.lean) | The slow path of `powf` between two neighbors, with an exact test for ties |
| [`power_round.h`](../kernels/math64/power_round.h), [`Math64/PowerRound`](../real/AsIfReal/Math64/PowerRound.lean) | The last step of `exp`, `exp2` and `exp10`: from the pair to the result, with the exact comparison where it is needed |
| [`exp_core.h`](../kernels/math64/exp_core.h), [`Math64/ExpCore`](../real/AsIfReal/Math64/ExpCore.lean) | `2^(j/128) * exp(r)` as a pair of doubles, with an error below 17/2⁷⁴ of `2^(j/128)` |
| [`log_core.h`](../kernels/math64/log_core.h), [`Math64/LogCore`](../real/AsIfReal/Math64/LogCore.lean) | `ln(x)` as a pair of doubles, with an error of at most 2⁻⁷² and of at most 2⁻⁶⁵ of the result |
| [`Float64/Program`](../AsIf/Float64/Program.lean), [`Example`](../AsIf/Float64/Example.lean), [`Math64/Program`](../real/AsIfReal/Math64/Program.lean) | A checker for straight-line binary64 code: the kernel computes a bound for the error of every result, also for double-doubles and for each row of a table. The example shows that it refuses a bound that is too small, a dropped error word and a wrong constant |
| [`trig_core.h`](../kernels/math64/trig_core.h), [`Math64/SineCore`](../real/AsIfReal/Math64/SineCore.lean), [`SineRound`](../real/AsIfReal/Math64/SineRound.lean), [`SineClose`](../real/AsIfReal/Math64/SineClose.lean) | The sine of an angle in the first quarter turn as a pair of doubles, with a relative error below 2⁻⁶⁶, and its rounding |
| [`trig_turn.h`](../kernels/math64/trig_turn.h), [`Math64/Turn`](../real/AsIfReal/Math64/Turn.lean) | The exact split into half turns and the steps of `sinpi` and `cospi` |
| [`trig_reduce.h`](../kernels/math64/trig_reduce.h), [`Math64/TrigReduce`](../real/AsIfReal/Math64/TrigReduce.lean) | A number from 2⁻²⁷ up to the largest one modulo a quarter turn, with an error below 2⁻⁷² of the angle. `separation` proves how close a binary64 number can come to a multiple of a quarter turn |
| [`log_round.h`](../kernels/math64/log_round.h), [`Math64/LogRound`](../real/AsIfReal/Math64/LogRound.lean) | The last step of `log`, `log2` and `log10` |
| [`dd.h`](../kernels/math64/dd.h), [`Math64/DdOps`](../real/AsIfReal/Math64/DdOps.lean) | Sums, products, quotients and roots of double-doubles. `Approx κ ε x X` says that the pair `x` is `X` up to the relative error `ε`, with a low word of at most `κ` of the high one, and each operation has a rule for it |
| [`dd_round.h`](../kernels/math64/dd_round.h), [`Math64/DdRound`](../real/AsIfReal/Math64/DdRound.lean) | From a double-double with a relative error to the result or to the two neighbors around it, for an error bound of 9/10 · 2⁻ᵇ with `b` from 56 to 100, and also for subnormal results |
| [`hyper_side.h`](../kernels/math64/hyper_side.h), [`Math64/HyperSide`](../real/AsIfReal/Math64/HyperSide.lean) | Whether `e^t - 1`, `1 - e^-t`, `sinh t`, `cosh t` or `tanh t` is above or below a number, with series of growing precision |
| [`expm1_core.h`](../kernels/math64/expm1_core.h), [`Math64/Expm1Core`](../real/AsIfReal/Math64/Expm1Core.lean), [`log_dd.h`](../kernels/math64/log_dd.h), [`Math64/LogDd`](../real/AsIfReal/Math64/LogDd.lean) | `e^x - 1` and the logarithm of a pair of doubles, as pairs with a relative error |
| [`atan_core.h`](../kernels/math64/atan_core.h), [`Math64/AtanPoint`](../real/AsIfReal/Math64/AtanPoint.lean) | The angle of a point as a pair of doubles, with an error below 6/10 · 2⁻⁶⁷ of it |
| [`tan_side.h`](../kernels/math64/tan_side.h), [`Math64/TanSide`](../real/AsIfReal/Math64/TanSide.lean) | The same comparison as in `trig_side.h` for `tan` and `tan(πx)` |
| [`pow_core.h`](../kernels/math64/pow_core.h), [`Math64/PowLn`](../real/AsIfReal/Math64/PowLn.lean), [`pow_near.h`](../kernels/math64/pow_near.h), [`Math64/PowNear`](../real/AsIfReal/Math64/PowNear.lean) | The logarithm of `pow` with an error below 9/8 · 2⁻⁷⁶ of it, and its slow path with the exact test for ties |
| [`Math64/Near`](../real/AsIfReal/Math64/Near.lean) | Error chains of plain binary64 operations: a word near a real number, through sums, products and FMA |
| [`Math64/Irrational`](../real/AsIfReal/Math64/Irrational.lean) | Where `exp`, `log`, `sin`, `cos`, `tan`, `arctan`, `2^x`, `log2` and `x^y` take dyadic values. Everywhere else a result is never a midpoint, so a slow path that doubles its precision ends |

## Tests

The [Linux record](../tests/oracle/evidence/math64-ci.json) covers the
[compiled tests](../tests/kernels/math64) on one Ryzen 9 9950X. Run
`make portable-math64` for all three [CI groups](verification-tiers.md#larger-domain-math-tests).
For a portable review of the results, run `python3 -BO tests/oracle/math64_record.py`.

* `oracle-math64` and `oracle-math64-sanitize` each made 271,068,234
  comparisons with no mismatch. This includes 259,658,840 in 38 public
  function tests and the remainder in 11 helper tests. The inputs include
  format boundaries, hard rounding cases and pseudorandom words. Counts
  include repeats. The two runs use the same tests.
* `oracle-math64-modes` also recorded 1,613,414,576 completed calls
  across four rounding modes with flushing on and off. The
  [driver](../tests/kernels/math64/modes.h) checks the active environment,
  return and sanitizer diagnostics. Wrong values in the other modes are
  possible. Even the sign of a rounding error is a weak control. Rounding
  both signs of one third cannot distinguish nearest from toward zero.

### What detected each fault?

The [reader](../tests/oracle/math64_record.py) matches each report to a
specific edit and detector. The [controls](../benchmarks/test_math64_record.py)
change counts, diagnostics, modes and source sites. The current three
groups contain **603 edits**.

| Group | Edits | Observed detector |
|---|---:|---|
| Result and helper tests | 531 | 526 numerical mismatches, four excessive guess failures and one leak |
| Sanitizer tests | 64 | 59 runtime reports, three leaks at exit, one compiler diagnostic and one numerical mismatch |
| Environment tests | 8 | Five runtime reports and three watchdogs in named helpers |

For instance, changing a [cube-root guess](../tests/kernels/math64/cbrt.c)
can leave every output correct because the exact search repairs it.
Counting the lost fast path as an incorrect result would misidentify the
detector. A leak reported at exit also gives no basis for blaming the
last input. A watchdog diagnoses a failure to make progress within the
test's limit. It supplies no proof of nontermination.

Five outermost regions lack recorded sanitizer coverage, including the
two allocation guards in [base.h](../kernels/math64/base.h). A process
that exits through a guard can miss the profile flush. The report leaves
those counters missing.

The [older two-host summary](../tests/oracle/evidence/math64-tests.txt)
agrees on comparison counts. It lists six sanitizer edits in `ln_side`.
The [source](../tests/kernels/math64/ln_side.c) lists seven, as did the
source at `3be9e7f0536d`. The old total of 602 cannot establish which
edits ran then. We retain that record separately from the new evidence.

[`core_math64.py`](../tests/oracle/core_math64.py) compares the functions with
[CORE-MATH](https://core-math.gitlabpages.inria.fr/), a correctly rounded library that this repository
does not include, on 10⁹ random inputs each and on the hard inputs that CORE-MATH lists. The
[log](../tests/oracle/evidence/core-math64.txt) has the run for 34 of the 38 functions. CORE-MATH has
no `fma`, `fmod`, `fmaf` and `fmodf`. This run, on an Apple M5 Pro with Clang 23.1.5, has no mismatch.
Two NaN results count as equal, and for a signaling NaN any result is accepted.

## Limits

- The translation from C to Lean, the compiler and its flags are trusted. C that the translators accept
  and misread would not be noticed. A search on 2026-12-23 found more than 40 such forms. No header had
  one, and the translators now refuse them or read them right, which their
  [tests](../tests/oracle/test_lean_core64.py) check.
- The Lean operations give a value where C leaves the behavior undefined: signed overflow, a shift by
  the width or more, `<<` of a signed number that is negative or overflows, an integer division by
  zero, a conversion to an integer out of range, `clzll(0)`, an index outside an array, and a size
  below 0 or from 2⁶⁴ on. For every function in the table a theorem `as_if_…_cr_is_defined` proves that
  this never happens, for all inputs. The list of these operations is trusted, and so is the check of
  the memory rules on the text of the program: each array is freed once and has one name, and no
  variable is read without a value. Annex F of C is assumed: a floating-point division by zero and a
  conversion to `float` out of range give an infinity, and 0/0, inf - inf, 0 · inf and an operation on
  a NaN give a NaN.
- Rounding is to nearest even with gradual underflow, and the caller must not change this. Otherwise
  results can be wrong and no theorem holds. That the functions then still stay in their tables and
  return is tested on a sample (`make oracle-math64-modes`). Exception flags and `errno` are not
  covered.
- Without `-ffp-contract=off` the compiler may fuse more operations than the proofs are about, and
  nothing in the headers detects that.
- The source model gives sufficient fuel for each input. In
  [`base.h`](../kernels/math64/base.h), `asif_m64_limbs` aborts on allocation
  failure and `asif_m64_more` aborts at `n ≥ 2^54` on the required 64-bit `size_t`.
  The separate [linked-image proofs](machine-code.md#what-is-proved) allow a
  modeled abort for 30 of the 38 entry points.
- A NaN result is one fixed word in the model. C may return another NaN. That no function takes
  another path because of the bits of a NaN is not a theorem: the generator of the conditions stops at
  each place that reads the bits of a computed number, unless it is in a reviewed list with a reason.
  [`test_lean_defined64.py`](../tests/oracle/test_lean_defined64.py) also runs the functions with
  other bits for each NaN, on a sample.
- A signaling NaN counts as a quiet one. So `hypotf` and `hypot` of it and an infinity are infinity,
  and `powf(1, y)`, `powf(x, 0)`, `pow(1, y)` and `pow(x, 0)` are 1 for it too. C leaves these cases
  open, and CORE-MATH returns a NaN there.
