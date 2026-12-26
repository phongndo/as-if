# The same cube-root word can hide an invalid shift

[Method](methodology.md) · [Proof](../real/AsIfReal/CbrtDefined.lean) · [Generated calculation](../real/AsIfReal/CbrtSource.lean) · [Original C](../kernels/x86_64/math_core_cr.h#L2590) · [Machine comparison](scalar-words.md) · [A guard inside a reduction loop](reduction-windows.md#from-typed-c-to-an-experiment)

Take `x = 0.5f`. The cube-root algorithm gets `q = 49` and adjusts
the exponent of an intermediate result. Both expressions below add
the bits `ff800000` in the [word model](../AsIf/MathCore/Source.lean#L2541).

```c
(uint32_t)((q - 50) << 23)    // Historical
((uint32_t)(q - 50) << 23)    // Current
```

The first shifts a negative signed value. The second converts it before
shifting. The [C11 draft, section 6.5.7](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=113)
allows modular arithmetic for the latter. The historical expression
has undefined behavior. The distinction survives even when a compiler
[emits identical object files](math-core-cr.md#the-cube-root-shift).

## Two observations of one input

[`Checked32`](../real/AsIfReal/Checked32.lean) gives each expression a
type, a total value and a separate bit for its preconditions. A binding
requires the initializer even if the variable goes unused. A branch
requires its condition and only the selected arm. A failed precondition
withholds the result. This changes what a proof has to establish.

| Question | Result for every binary32 word | Proof |
| --- | --- | --- |
| Do the total values agree? | Both programs reduce to the existing word definition. | [`erased`](../real/AsIfReal/CbrtDefined.lean) |
| When do the checks pass? | Always for the current code. The old code fails exactly for $0<\lvert x\rvert<1$. | [`defined`](../real/AsIfReal/CbrtDefined.lean) |
| What can the checked computation return? | The current program always returns the word of the cube-root specification. | [`correct`](../real/AsIfReal/CbrtDefined.lean) and [`cbrt_correct`](../AsIf/MathCore/Cbrt.lean) |

The model uses the [binary32 operations](../AsIf/MathCore/C.lean)
with nearest-even rounding, subnormals, signed zeros, infinities
and a canonical quiet NaN. It does not promise a particular machine
NaN payload, floating-point exceptions or `errno`. In particular a
hardware `x+x` may preserve input payload bits. See the
[raw word experiment](nan-messages.md).

## Why the checks pass

1. The branches for zero and exceptional words return before normalization.
   Only a nonzero subnormal reaches the [leading-zero count](https://gcc.gnu.org/onlinedocs/gcc/Bit-Operation-Builtins.html).
   Its shift is between 1 and 23 places. In the other branch the
   unsigned exponent fits in a signed `int`. Both branches initialize
   the significand and exponent.
2. Let $E=e+150$ for the unbiased exponent $e$. The
   [field bounds](../AsIf/Float/CbrtKernel.lean) give $1\le E\le277$.
   The [kernel check](../real/AsIfReal/CbrtDefined.lean) includes zero
   as a harmless extra case. Multiplying by 43,691 and shifting right
   17 places gives $q=\lfloor E/3\rfloor$, with $0\le E-3q<3$.
   The product fits, the signed right shift operates on a nonnegative
   input and every subsequent signed integer operation fits.
3. The divisor is three times the rounded square of a polynomial estimate.
   We can rule out both signs of zero **without a second polynomial
   analysis**. Dividing one by either zero gives an infinity. The final
   fused multiply-add consumes that reciprocal as a factor. With an
   infinite factor it must produce an infinity or a NaN, including
   when the other factor is zero. But the [existing midpoint certificate](../AsIf/Float/CbrtCases.lean)
   forces this particular result to be finite. [`inverse` and `core_bound`](../real/AsIfReal/CbrtDefined.lean)
   connect that argument to the exact denominator.
4. For the final shift, $q-50$ is negative exactly when $E<150$.
   Otherwise its maximum is $92-50=42$, small enough even when
   multiplied by $2^{23}$. Counting the magnitudes below one without
   zero, for both signs, gives $2(\mathtt{0x3f800000}-1)=2{,}130{,}706{,}430$
   refusals of the historical expression. [The independent exponent calculation](../tests/oracle/cbrt_shift.py)
   also probes the class endpoints.

## Trust boundary

[The translator](../tests/oracle/checked32.py) reads the types after
Clang's implicit conversions. It lowers the current header and a
[byte-checked reconstruction](../tools/math32_history.py) of the old
one. Both must regenerate the entire tracked word module. In the
typed output only the exponent adjustment may differ. This covers
one entry point in the scalar header. Its count of 74 translated
operations includes conditional expressions and conversions, with
the operations [listed by kind](../tests/oracle/checked32_controls.py).
Bindings and statement-level branch selection are separate.

Assume 32-bit `int` and `unsigned int`, two's complement and the
specified bit casts. The fragment checks representability before
signed arithmetic and left shifts, bounds on shift counts, nonzero
arguments to the leading-zero builtin and a nonzero floating divisor.
It also insists on nonnegative signed right shifts and representable
unsigned-to-signed conversions, avoiding [implementation-defined choices](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=69).
A refusal under these extra conditions alone need not mean undefined
behavior in C.

The proof begins at generated definitions. The C parser, AST translation,
type and primitive conventions, and the compiler remain review obligations.
See [what the linked code proves](machine-code.md) and
[what the sanitizers measure](scalar-words.md) for separate evidence.

## Reproduce the distinction

`make oracle-lean-source` regenerates both views and checks the tracked
definitions. `make proof-real` also runs the
[guard controls](../tests/oracle/checked32_controls.py).
Each example has to establish **two facts together** in Lean. An input
fails the guard and nevertheless has the same total word as the original.
A second input must pass with the same word. The edited C is never run.

For example, hoisting the leading-zero count across the zero return
breaks negative zero. Shifting `r+512` by 23 signed places discards
exactly $2^{32}$ from the mathematical product. A zero left operand
still fails at a count of 32. A division by zero in an unused
initializer fails, while an invalid operation in an unselected arm
does not. The translator also has to reject two uninitialized reads
for the expected reasons.

The [shift study](shift-guards.md) asks the converse question. If the
only information returned is a guard verdict, which inputs suffice
to recover every distinction visible to that interface?
