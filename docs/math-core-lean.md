# Proving the math core in Lean

[Math core](math-core-cr.md) · [Independent audit](math-audit.md) · [Claim register](claim-register.md)

The [math core](math-core-cr.md) has 100 binary32 functions that were tested on
all 2³² inputs. This page tracks which of them are also proved in Lean 4, and
how. **2 of 100 are proved: `cbrtf` and `exp2f`.** All 100 have a Lean definition
generated from the C source, which is what a proof is about.

## From C to Lean

[`lean_core.py`](../tests/oracle/lean_core.py) reads Clang's syntax tree of
[`math_core_cr.h`](../kernels/x86_64/math_core_cr.h), where every type and
conversion is explicit, and writes
[`Source.lean`](../AsIf/MathCore/Source.lean): the 100 functions, `sincosf`, 53
helpers and 382 tables. It stops at any construct that it does not know. The
operations are defined in [`C.lean`](../AsIf/MathCore/C.lean) with the project's
exact nearest-even arithmetic.

The translation is trusted, so three checks guard it:

- `make oracle-lean-source` translates again and fails if the tracked file
  differs from the C source.
- `make oracle-lean-core` runs the Lean definitions and the compiled C code. Each
  of 18 operations gets 17,412 operand triples: ties, equal operands and the edges
  of the format. Each function then gets 456 words. This is a sample.
- The operations need their own test. With only the functions compared, `rintf`
  with ties rounded down and `<` replaced by `<=` both passed.
  [`mutations.py`](../tests/mutations.py) keeps these two defects.

Limits of the model: a NaN result is `0x7fc00000`, while C may keep a payload.
Signed overflow wraps, while C leaves it undefined. A `while` loop is cut after 64
steps.

## What is proved for `cbrtf`

[`cbrt_correct`](../AsIf/MathCore/Cbrt.lean) states that for every 32-bit word `x`

```lean
(as_if_cbrtf_cr x).toNat = Cbrt.cbrt F 0x7fc00000 x.toNat
```

- **Right side.** [`Cbrt.cbrt`](../AsIf/Float/Cbrt.lean) is ∛x rounded to
  nearest even. It is defined by comparing x with the cubes of midpoints, in
  integers. `mag_optimal` proves that no other binary32 value is as close to ∛x,
  and `no_tie` that ties do not occur. Zeros and infinities keep their sign.
- **Left side.** The generated definition of the C function. `cbrt_eq` proves that
  it equals the [kernel](../AsIf/Float/CbrtKernel.lean) that the analysis below is
  about, for every word. There is no error-bound axiom.
- **Hypotheses.** None. The theorem covers subnormals, zeros, infinities and
  NaNs.

## What is proved for `exp2f`

[`exp2f_correct`](../real/AsIfReal/Exp2.lean) states that for every finite word `x`

```lean
Nearest ((2:ℝ)^(real x)) (as_if_exp2f_cr x)
```

- **`Nearest v y`** is [defined](../real/AsIfReal/Nearest.lean) for a positive real
  number `v`: `y` is the word that the midpoints between neighboring words select,
  ties to even, with subnormal results and overflow to infinity. `Nearest.unique`
  proves that there is only one such word, and `Nearest.closest` that no other
  finite word is closer to `v`.
- **`2^x`** is Mathlib's real power, and `real x` is the exact value of the word.
- **Hypotheses.** Only that `x` is finite. `exp2f_special` covers the rest:
  infinities, and that a NaN gives a NaN.

Mathlib is needed for the real function only. [`real/`](../real/lakefile.toml) is a
separate package, so the main library still has no dependency.

## What these proofs do not cover

- **The compiled code.** The translation from C to Lean, the compiler and its flags
  are trusted here. The [exhaustive runs](math-core-cr.md) test the compiled code.
- **Other environments.** Rounding is to nearest even with gradual underflow.
- **The AVX-512, NEON, Metal and CUDA versions.** They have exhaustive runs only.

## Method

The computed value before the last rounding must lie on the right side of every
midpoint. The proofs split that into an error bound and a separation.

1. **Error analysis.** [`Program`](../AsIf/Float/Program.lean) takes a list of
   binary32 operations. It tracks each value as a polynomial in the input and one
   symbol per rounding, with rational coefficients and a remainder. Cancellation
   between correlated errors is kept, which interval arithmetic would lose.
   `check_sound` proves that a successful check bounds the distance from the
   computed value to a polynomial.
2. **Separation.** A sweep proves that the exact value is farther from every
   midpoint than that bound, except on a short list of inputs. It evaluates a
   polynomial in many packed lanes of one large integer, so one kernel step handles
   thousands of inputs. For `cbrtf`, [`CbrtGap`](../AsIf/Float/CbrtGap.lean) uses the
   cubic that decides the side. For `exp2f`, [`Sweep`](../AsIf/Float/Sweep.lean) uses
   a Taylor polynomial with rational coefficients of any degree.
3. **Exceptions.** The kernel runs the whole program on the listed inputs: 414 for
   `cbrtf` and [598 reduced arguments](../AsIf/MathCore/Exp2Grid.lean) for `exp2f`.
   How a list was found does not matter: an input missing from it makes step 2
   fail.
4. **Exponents.** The exponent scales the result. [`Cut`](../AsIf/MathCore/Cut.lean)
   carries the comparison from one binade to all of them, subnormal results
   included.
5. **The real function.** For `exp2f`, Mathlib bounds the distance from the
   polynomial to 2^x by 2^-80, which is far below the separation.

The C code of `exp2f` looks up 14 inputs in a table, because the arithmetic alone
rounds them wrong. The proof confirms that: for one of them,
[`hard_input_is_wrong`](../AsIf/MathCore/Exp2Reject.lean) shows the wrong side, and
`selected_entry` proves all 14 table results.

The kernel evaluates all of this. `native_decide` is not used, so the compiler
of Lean is not trusted. The long computations are in
[`CbrtCases`](../AsIf/Float/CbrtCases.lean), [`Exp2Cells`](../AsIf/MathCore/Exp2Cells.lean)
and `Exp2Binades{Low,High}`, which take minutes on one thread. The kernel keeps every
number of a computation until its theorem is checked, so each theorem there covers a
few runs only. Joined into one theorem per module, they needed 22 to 30 GiB and did not
build on the 32 GB host.

## Check it

```sh
make proof                 # builds the theorem and audits its axioms
make replay                # checks every declaration again with leanchecker
make proof-real            # the same for real/, after a download of Mathlib's cache
make oracle-lean-source    # compares the generated definitions with the C source
make oracle-lean-core      # runs them against the compiled C code
```

[`CbrtReject`](../AsIf/Float/CbrtReject.lean) and
[`Exp2Reject`](../AsIf/MathCore/Exp2Reject.lean) prove that the checks fail when an
exception is missing, when an error term is dropped, when a constant is wrong, or
when a table result is one unit off. [`mutations.py`](../tests/mutations.py) edits the C function, a
generated table and two operations.
