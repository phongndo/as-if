# Proving the math core in Lean

[Math core](math-core-cr.md) · [Independent audit](math-audit.md) · [Claim register](claim-register.md)

The [math core](math-core-cr.md) has 100 binary32 functions that were tested on
all 2³² inputs. This page tracks which of them are also proved in Lean 4, and
how. **1 of 100 is proved: `cbrtf`.**

## What is proved for `cbrtf`

[`CbrtKernel.kernel_eq`](../AsIf/Float/CbrtKernel.lean) states that for every
32-bit word `x`

```lean
(kernel x).toNat = Cbrt.cbrt F 0x7fc00000 x.toNat
```

- **Right side.** [`Cbrt.cbrt`](../AsIf/Float/Cbrt.lean) is ∛x rounded to
  nearest even. It is defined by comparing x with the cubes of midpoints, in
  integers. `mag_optimal` proves that no other binary32 value is as close to ∛x,
  and `no_tie` that ties do not occur. Zeros and infinities keep their sign.
- **Left side.** `kernel` is the C function `as_if_cbrtf_cr` written in Lean,
  operation by operation. Each binary32 operation is the project's exact
  nearest-even definition. There is no error-bound axiom.
- **Hypotheses.** None. The theorem covers subnormals, zeros, infinities and
  NaNs.

What it does not cover:

- **The compiled code.** The link from C to Lean is a source comparison, not a
  proof. [`lean_source.py`](../tests/oracle/lean_source.py) parses both and
  compares every binary32 operation, operand and constant, and holds a reviewed
  copy of the integer steps. The compiler and its flags remain trusted here. The
  [exhaustive runs](math-core-cr.md) test the compiled code.
- **NaN payloads.** C returns `x + x`. Lean returns `0x7fc00000`.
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
make oracle-lean-source    # compares the C function with the Lean definition
```

[`CbrtReject`](../AsIf/Float/CbrtReject.lean) proves that the checks of steps 1
and 2 fail when an exception is missing, when an error term is dropped, or when a
constant is wrong. `lean_source.py` plants ten wrong edits on every run, and fails
if one is accepted. [`mutations.py`](../tests/mutations.py) edits the C function and
the Lean definition.
