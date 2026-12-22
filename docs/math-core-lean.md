# Proving the math core in Lean

[Math core](math-core-cr.md) · [Independent audit](math-audit.md) · [Claim register](claim-register.md)

The [math core](math-core-cr.md) has 100 binary32 functions that were tested on
all 2³² inputs. This page tracks which of them are also proved in Lean 4, and
how. **1 of 100 is proved: `cbrtf`.** All 100 have a Lean definition generated
from the C source, which is what a proof is about.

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

What it does not cover:

- **The compiled code.** The translation from C to Lean, the compiler and its flags
  are trusted here. The [exhaustive runs](math-core-cr.md) test the compiled code.
- **Other environments.** Rounding is to nearest even with gradual underflow.
- **The AVX-512, NEON, Metal and CUDA versions.** They have exhaustive runs only.

## Method

The significand and the exponent residue give 3 · 2²³ cases. The exponent only
scales the result. For each case the proof needs the computed value before the
last rounding to lie on the right side of every midpoint.

1. **Error analysis.** [`Program`](../AsIf/Float/Program.lean) takes a list of
   binary32 operations. It tracks each value as a polynomial in the input offset
   and one symbol per rounding, with rational coefficients and a remainder.
   Cancellation between correlated errors is kept, which interval arithmetic
   would lose. `check_sound` proves that a successful check bounds the distance
   from the computed value to the exact root. The check runs on 16 blocks per
   residue.
2. **Separation.** [`CbrtGap`](../AsIf/Float/CbrtGap.lean) proves that ∛x is
   farther from every midpoint than that bound, except on a short list of inputs.
   It evaluates a cubic in many packed lanes of one large integer, so one kernel
   step handles thousands of inputs.
3. **Exceptions.** The kernel runs the whole program on the 414 listed inputs.
   How the list was found does not matter: an input missing from it makes
   step 2 fail.

The kernel evaluates all of this. `native_decide` is not used, so the compiler
of Lean is not trusted. [`CbrtCases`](../AsIf/Float/CbrtCases.lean) holds the
computations and takes about four minutes on one thread.

Steps 1 and 3 are generic. Step 2 needs a polynomial whose sign decides the
question, which exists directly for algebraic functions such as roots,
quotients and their combinations.

## Check it

```sh
make proof                 # builds the theorem and audits its axioms
make replay                # checks every declaration again with leanchecker
make oracle-lean-source    # compares the generated definitions with the C source
make oracle-lean-core      # runs them against the compiled C code
```

[`CbrtReject`](../AsIf/Float/CbrtReject.lean) proves that the checks of steps 1
and 2 fail when an exception is missing, when an error term is dropped, or when a
constant is wrong. [`mutations.py`](../tests/mutations.py) edits the C function, a
generated table and two operations.
