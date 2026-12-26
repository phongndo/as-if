# Math functions as StableHLO text for a TPU

[Beyond 2³² inputs](math64-lean.md) · [Math core](math-core-lean.md) · [JAX arithmetic](jax-audit.md) · [Accelerators](accelerators.md)

[`kernels/tpu/hlo`](../kernels/tpu/hlo) has two texts in StableHLO, the input language of XLA. They
hold the functions of `kernels/math64` and of the binary32 math core, for 2²⁰ inputs at a time. A
Lean proof can start from these texts, because each function in them is one definition of
[AsIf/Math64/Source](../AsIf/Math64/Source) or
[AsIf/MathCore/Source.lean](../AsIf/MathCore/Source.lean), operation by operation.
[Theorems about the texts](tpu-text.md) describes the result and flag contracts.
This page compares their assumptions with observations on a specific TPU and CPU backend.

The machine code of a TPU is not public. Nothing here is about that code. The claims about the device
are tests, and every test is a sample unless it says that it ran all inputs.

## What a TPU does with floating point

The [survey](../tests/cross/tpu_primitives.py) sends one operation at a time as StableHLO text, for
2²⁰ rows of discriminating and random words. The reference is the arithmetic of the
host. For the five float operations `+ - * /` and `sqrt` the survey first compares 40,000 rows of it
with exact integers in Python. The comparison of floats has to notice a changed bit, and so does that
of the four `bitcast_convert` between integers. The other integer rows have no such check of their own.

One Colab runtime with a TPU v5e (`v5e1`, reported as `TPU v5 lite`, one device), JAX and jaxlib
0.11.2, libtpu 0.0.50, runtime built 2026-10-07 (cl/994787025), no `XLA_FLAGS`, and Colab's own
`LIBTPU_INIT_ARGS=--xla_tpu_use_enhanced_launch_barrier=true`. Logs:
[TPU](../tests/oracle/evidence/tpu-primitives-v5e1.txt) and [CPU
backend](../tests/oracle/evidence/tpu-primitives-cpu.txt), the latter on an Apple silicon Mac.
"Normal" counts the rows whose operands and result are 0 or normal.

| Operation, rows that differ from IEEE 754 | TPU v5e, normal | CPU backend, normal | Subnormal numbers on the TPU |
| --- | --- | --- | --- |
| binary32 `+` | 0 of 1,042,494 | 0 | operands and results become 0 |
| binary32 `*` | 0 of 1,031,508 | 8 | the same |
| binary32 `/` | 346,868 of 1,031,359 | 0 | the same |
| binary32 `sqrt` | 441,523 of 1,045,359 | 0 | operands become 0 |
| binary32 `x*y+z`, two roundings | 0 of 1,042,494 | 583,131 | operands become 0 |
| binary32 `x/3` | 347,478 of 1,042,494 | 347,478 | |
| binary32 `x*z + y*z` | 377,302 of 1,042,494 | 205,662 | |
| binary32 comparisons | 0 of 1,042,509 | 0 | equal to 0 |
| binary64 there and back | 679,754 of 1,047,202 | 0 | become 0 |
| binary64 `+` | 693,311 of 1,046,079 | 0 | become 0 |
| binary64 `*` | 925,640 of 1,042,782 | 8 | become 0 |
| binary64 `/` | 927,945 of 1,042,720 | 0 | become 0 |
| binary64 `sqrt` | 994,360 of 1,047,202 | 0 | become 0 |
| `ui32` and `ui64` `+ - * / %`, shifts, `clz`, bits, `gather` | 0 of 1,048,576 each | 0 | |
| `convert` and `bitcast_convert` between integers and binary32 | 0 | 0 | kept |

The 8 products on the CPU backend are the least normal number times 1 − 2⁻²⁴. They round up to the
least normal number, and that processor returns 0 because the exact product is below it. The TPU
returns the rounded product.

The following observations are specific to those rows and compiler versions.

* **Binary64 round trips changed words.** With `jax_enable_x64`, the
  `bitcast_convert` result for `c159f10f035fa8af` was `cacf8878 bd57ea2c`, consistent
  with two binary32 numbers whose sum is near −6800444.05. A sum of numbers with
  close exponents had relative errors up to 2⁻⁴⁶·⁸ and a difference up to 2⁻³⁰·⁸.
* **Binary32 sums and products** matched the reference for the normal rows.
  Subnormal operands and results became 0, and comparisons treated a subnormal number as 0.
* **binary32 quotients and roots are wrong** in the last bit for about a third and two fifths of the
  random rows.
* **Contraction depends on the backend.** For the normal rows, `x*y+z` agreed
  with two roundings on the TPU. The CPU backend differed on 583,131 of them.
  A proof requiring a particular rounding sequence needs an additional assumption.
* **Other binary32 formulas** gave results consistent with replacing `x/3` by
  a product with a rounded reciprocal, `(x*3)*0.1` by one product, and
  `x*z + y*z` by `(x+y)*z`. The results alone do not identify the instructions.
* **Integers are integers.** Sums, products, quotients, shifts, comparisons, `count_leading_zeros`,
  conversions and table lookups of 32 and 64 bits had no wrong row, except in the case that StableHLO
  leaves open: a signed 64-bit quotient by 0.

The texts use integer operations. An error-free transformation of binary32 sums would also need a
promise that XLA leaves the formula alone, and that no operand gets subnormal.

## The texts

[`tools/hlo64.py`](../tools/hlo64.py) writes them with
[`math64_hlo.py`](../kernels/tpu/math64_hlo.py) and [`math32_hlo.py`](../kernels/tpu/math32_hlo.py),
and `check` writes them again and compares. It also reads every line with a grammar of 26 forms and
refuses anything else, so no floating-point type can get in. The generators are not trusted. What
counts is the text.

| Lean | StableHLO |
| --- | --- |
| a definition, and a call | one `func.func`, and `func.call` |
| `W`, `W64` | `ui32`, `ui64` in each lane |
| `W128` | two `ui64`, and functions named `u128_…` and `u64_mul_wide` |
| `+`, `-`, `*` | `add`, `subtract`, `multiply` |
| `udiv`, `urem` | `divide`, `remainder`, with 1 for a divisor 0 and a `select` after it |
| `&&&`, `\|\|\|`, `^^^`, `~~~` | `and`, `or`, `xor`, `not` |
| `<<<`, `>>>`, `sshiftRight` | `shift_left`, `shift_right_logical`, `shift_right_arithmetic` |
| `ult`, `ule`, `slt`, `sle`, `==`, `!=` | `compare`, `UNSIGNED` or `SIGNED` |
| `cond` | `select`. Both branches run in every lane |
| `loop f n s` | `while` with a counter from 0 to `n` |
| a table, `at1`, `getD` | a constant and `gather`, then a `select` that gives 0 outside the table |
| `clz x` | `count_leading_zeros` of `x or 1`, because Lean has 31 or 63 for 0 |
| `Option` | a flag, true for `some`, and the value |
| a natural number as an argument | part of the name of the function |
| binary64 or binary32 arithmetic | a call of `soft_…` or `soft32_…` |

One case differs from Lean: the high word of a 128-bit `urem` is the constant 0 in the text, also for a
divisor 0, where Lean gives the dividend. Every use in these texts takes only the low 64 bits.

The functions `soft_…` and `soft32_…` compute one rounded operation with integers. Their sources are
the strings `SOFT` and `SOFT32` of `math64_hlo.py`, in the same subset of Lean as the definitions.
[Lean proves](tpu-text.md#what-has-to-be-read) that each of them is the operation of `AsIf.Math64` or
`AsIf.MathCore` that it stands for.

Some loops have a number of steps that depends on the input. In the text they have a fixed number,
and a lane that is done keeps its state: 32 steps in `fmod`, 7 in `fmodf`, 34 and 32 in the ties of
`pow`, 16 and 8 in those of `powf`, 2 and 41 in `tgammaf`, 8 in `lgammaf`, 36 and 16 in the fraction
of E₁, and 4 in `lambert_w0f`. [Lean proves](tpu-text.md#how-a-proof-goes) that these numbers are
enough for every input.

A slow path repeats a computation with more and more limbs. The text has a fixed `fuel`:

* `cbrt`, `rsqrt`, `fma`, `fmod`, `hypot`, `fmaf`, `fmodf` and `hypotf` have no slow path, and are
  complete. So are the 100 functions of one binary32.
* The other 30 have `fuel = 0`, the fast path. A false flag leaves a lane open
  and the caller has to compute it elsewhere. This includes `powf` and `atan2f`.
* `exp`, `exp2`, `exp10`, `log`, `log2` and `log10` also have `fuel = 1`, with 7 limbs.

## Assumptions about XLA

A proof about a text needs a meaning for its operations. The
[specification](https://github.com/openxla/stablehlo/blob/main/docs/spec.md), read at its commit
`e9efbf98` of 2026-11-19, leaves these cases open, and the texts need them:

| Case | Needed | Specification |
| --- | --- | --- |
| a sum, difference or product outside the type | modulo 2ⁿ | an error whose behavior the implementation defines |
| `convert` of a word that does not fit | the low bits | to be decided |
| a shift by the width or more | 0, or copies of the sign | says nothing |
| `bitcast_convert` between `ui32` and `i32`, and between `ui64` and `i64` | the same bits | the implementation defines how an element is represented |

The survey tests the first three on the device, for 32 and 64 bits, and found no other behavior.
That is not a promise of XLA for later versions. **The fourth was not tested on its own on the
TPU.** The survey got its four programs after that run. On the [CPU
backend](../tests/oracle/evidence/tpu-primitives-cpu.txt) each keeps the bits of all 2²⁰ rows, which
says nothing about a TPU. The log of the TPU has `bitcast_convert` only between words and floats,
and there the one from binary64 gives other bits, so the case is not an empty one. Its 184 lines in
`math32.mlir` and 112 in `math64.mlir` ran only as parts of the functions below.

The texts avoid the other open cases, a quotient and a remainder by 0. A `gather` outside its table
is not open: the specification moves the index into the table. The texts select 0 there, and the
theorems hold for any element.

## What ran

[`tpu_hlo.py`](../tests/cross/tpu_hlo.py) takes a function and those that it calls out of the
tracked file, character for character, adds a `main` that calls it, and gives this text to the
compiler of the device. Nothing is traced or built again. The reference is the C function that the
Lean definition comes from, compiled for the host of the device with `-O2 -ffp-contract=off`.
Results are compared as words, and two NaNs count as equal. A lane with a false flag has no result.
It is counted as open.

| Inputs | What they are |
| --- | --- |
| Edges | the list of [check.h](../tests/kernels/math64/check.h) with neighbors and both signs. For two arguments up to 900 × 900 pairs, for three 2¹⁹ random triples of them |
| Hard cases | for the binary64 text, inputs near a midpoint from the [tests](../tests/kernels/math64) and from the lists of CORE-MATH at its commit `441f0ee7`. Neither those lists nor its code are in this repository |
| Random | a third uniform words, the others with exponents near 1, and for more than one argument a third of the rows with close operands |

The runs of 2026-12-24, each with its report:

| Device | What ran | Edges | Hard cases | Random | Wrong | Open |
| --- | --- | --- | --- | --- | --- | --- |
| TPU v5e | [31 operations](../tests/oracle/evidence/tpu-hlo-parts-v5e1.json) `soft_…` and `soft32_…` | 3,763,074 |  | 146,800,640 | 0 | 7,027 |
| TPU v5e | [144 functions](../tests/oracle/evidence/tpu-hlo-functions-v5e1.json): the 38 of `kernels/math64`, the six slow paths, and the 100 of one binary32 | 2,311,140 | 12,575,980 | 1,163,919,360 | 0 | 754,996 |
| CPU backend | [44 functions](../tests/oracle/evidence/tpu-hlo-math64-cpu.json) of `math64.mlir`, with the six slow paths | 2,272,740 | 12,575,980 | 11,534,336 | 0 | 734,186 |
| CPU backend | [100 functions](../tests/oracle/evidence/tpu-hlo-math32-cpu.json) of `math32.mlir` | 38,400 |  | 26,214,400 | 0 | 0 |

The open lanes of the operations are conversions to an integer that does not hold the number.
The [TPU function report](../tests/oracle/evidence/tpu-hlo-functions-v5e1.json)
covers 33 binary64 functions, five multi-argument binary32 functions,
six additional precision variants and 100 unary binary32 functions. Of
1,178,806,480 sampled lanes, 754,996 had a false flag. The remaining
1,178,051,484 were compared with the host reference and had no recorded mismatch.

An open lane is not an error and not a pass. On the random inputs of these runs at most 1 lane in
2,600 is open, for `log1p`. The rate depends on how the inputs are drawn. On the hard cases it is up
to 28%, for `tanh`, because these inputs are chosen to defeat a fast path. The six slow paths left
none of their lanes open: the edges, the hard cases and 2²⁰ random inputs of each. That is a result
for these inputs, and no bound.

All 144 functions of the two texts ran on the TPU. XLA needs 10 to 11 minutes to compile a slow path
for the TPU.

**All inputs.** 23 functions of one binary32 also [ran on the
TPU](../tests/oracle/evidence/tpu-hlo-exhaustive-v5e1.json) with all 2³² words of the argument,
with no mismatch against the same C implementation. These functions were
`hypot1f`, `cbrtf`, `log_norm_pdf_f`, `cauchy_pdff`, `rsqrtf`, `softsignf`,
`lorentz_gammaf`, `rcbrtf`, `exp2f`, `exp10f`, `expf`, `exp_neg_sqf`, `sqrt1pm1f`, `laplace_cdff`,
`norm_pdf_f`, `log2f`, `rsqrt1pf`, `log10f`, `sechf`, `sigmoid_derivf`, `tanh_derivf`,
`gumbel_cdff`, `cospif`. These sweeps took 35 to 162 seconds each. The other 77 functions, most of
them larger, had no sweep. The report has 24 rows: for `erff` the harness estimated 807 seconds,
more than its limit of 200, and did not start the sweep, so that row has only edges and random
inputs.

**Planted changes.** The same test runs again with one bit of one constant of the text changed, up
to 30 times, until a result differs. On the TPU this was done for the 31 operations and for the 38
of the 144 functions that have at most 20,000 operations, because compiling a large function again
takes minutes. On the CPU backend it was done for all 144 functions. In every case a change was
seen. An earlier session, which is not in the reports, tried only 12 changes and saw none of them in
`hypot`, where a wrong first guess corrects itself. One changed bit that shows does not mean that
each would.

The logs of these sessions, which are not in this repository, have the line `Killed` six times and
give no reason. Three of these processes were stopped by hand, to change the plan. The other three
ended without that. Before the last of them the harness had printed 42 GB for its own memory, on a
host with 47 GB, and the number had grown from function to function, so a lack of memory is likely.
That is why `--fresh` gives each function a process of its own, with a time limit. The limit cut off
the slow path of `exp2` in one session, and its row comes from the next one.

A report has a row only for a function that was finished. Several processes and sessions can be
behind one report, all with the environment that it names: the rows of the 144 functions come from
three sessions, 94, 44 and 6 of them. Each session was a `v5e1` runtime of Colab, a v5e with one
chip. The reports do not say which chip.

## Limits

- The inputs are samples, except for the 23 functions with a full sweep on the TPU.
- One kind of TPU ran, a v5e with one chip. A v6e was asked for twice. The first request timed out,
  and the second was refused while the v5e was in use. Another generation, compiler or flag needs
  another run.
- The CPU backend ran with `--xla_disable_hlo_passes=fusion,call-inliner`, because XLA otherwise
  needs too long for the larger functions. It is a second implementation of StableHLO, not evidence
  about a TPU.
- The reference runs on another machine, but it is the same algorithm. An error in the algorithm
  would not show here. The [proofs](math64-lean.md) are about that.
- The reports have times. They are no benchmark, and no comparison with another kernel was made.

## Repeat it

```sh
python3 -B tools/hlo64.py check
python3 -B tools/hlo64.py planted
python3 -B tools/hlo64.py evidence
```

The first writes both texts again and compares. The second changes an operation, a constant and an
entry of a table, and adds an operation outside of the subset, and `check` has to refuse each. The
third reads the five reports. All of them have to be there, to come from the device that this page
names, to name the hashes of the tracked texts and to have no wrong row. The report of the full
sweeps has to have the 23 functions above and no other sweep. A planted constant has to be seen in
each function that this page says it was tried on, and the numbers of the table above have to be
those of the reports. The [reader](../tools/hlo64.py) derives the expected
functions and operation counts from the tracked texts. Inflating a count past
20,000 to drop a required TPU control must fail, as must an impossible open
count, a missing entry or relabeling `erff` as a full sweep. It checks 376
changed reports. It cannot reproduce the recorded output digests from these
summaries, verify the numbers in the running text or rule out every
reassignment of equal totals between functions.

A device run needs JAX and a C compiler:

```sh
python3 tests/cross/tpu_primitives.py
python3 -B tests/cross/tpu_lists.py WORK [--core-math DIR]
python3 tests/cross/tpu_hlo.py --hard WORK --fresh 600 --report REPORT.json
tests/cross/tpu_run.sh v5e1 OUT 3600 'COMMAND' FILE...
```

The last one runs a command on a Colab TPU. It costs compute units, and it stops the runtime at the
end, also after an error or if Colab allocates it late.
