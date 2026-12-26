# Theorems about the StableHLO texts

[The texts](hlo.md) · [Machine code](machine-code.md) · [Beyond 2³² inputs](math64-lean.md)

Lean reads the texts [`math64.mlir`](../kernels/tpu/hlo/math64.mlir) and
[`math32.mlir`](../kernels/tpu/hlo/math32.mlir) and proves that each public function in them
implements its definition in [AsIf/Math64/Source](../AsIf/Math64/Source) or
[AsIf/MathCore/Source.lean](../AsIf/MathCore/Source.lean) for every input. The definition
may return `none`. In that case the text must return a false flag and its output
word is unconstrained. A second step connects specified outputs to real numbers.
XLA and the device are outside the proof. The [device study](hlo.md#what-ran)
counts open lanes separately.

## The statements

[Text64/Module.lean](../AsIf/TPU/HLO/Text64/Module.lean) and
[Text32/Module.lean](../AsIf/TPU/HLO/Text32/Module.lean) have one theorem for each public
function. The 100 functions of one binary32 and eight of `math64.mlir` have no slow path, and the
theorem gives the result:

```lean
theorem as_if_cbrt_cr_text (E : Free) (x : BitVec 64) :
    run E Text64.module (txt% "@as_if_cbrt_cr") [.d x] = some [.d (Math64.as_if_cbrt_cr x)]
```

`run E M g a` is what the text `M` says about its function `g` in one lane with the arguments `a`.
`txt% "add"` is the number whose bytes are those letters. The others in `math64.mlir` return a
flag and a word:

```lean
theorem as_if_exp_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_exp_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_exp_cr 0 x = opt b v
```

`opt b v` is `some v` for a true flag and `none` for a false one.

**What the flag means for a caller.** The `0` is the number of steps of the slow path. For some
arguments it is not enough, and the definition gives `none`.

- *True*: the word is the correctly rounded result. More steps never change a result
  ([Fuel.lean](../AsIf/TPU/HLO/Fuel.lean)), and enough steps give the right one.
  [TPU64.lean](../real/AsIfReal/TPU64.lean) puts this into one theorem for each function, with the
  real number, the special values and the zeros in the statement.
- *False*: the word means nothing, and the caller has to compute this lane in another way. For
  `exp`, `exp2`, `exp10`, `log`, `log2` and `log10` that can be the text `_1`, which takes one
  more step and has a flag too. No theorem says for which arguments, or for how many, a flag is
  false.

A caller that ignores a false flag has no result guarantee for that lane.
The [`Gives` and `Flagged` contracts](../real/AsIfReal/TPU64.lean)
cover eight unflagged entries, 30 flagged entries and the six additional
flagged variants described above. In particular `powf` and `atan2f` return
binary32 words **with** flags.

The unary functions of `math32.mlir` have no flags.
[Spec32.lean](../real/AsIfReal/Machine/Spec32.lean) says what each
of the 100 functions has to return for every word, from the theorems of [the math
core](math-core-lean.md), and [TPU32.lean](../real/AsIfReal/TPU32.lean) proves that the text returns
it:

```lean
theorem expf (x : W) : Gives (txt% "@as_if_expf_cr") x (Spec32.expf.Right x)
```

For a NaN it says only that the result is a NaN.

## What has to be read

The theorems hold only as far as these are right. Nothing proves them.

| Trusted | What it says |
| --- | --- |
| [Text.lean](../AsIf/TPU/HLO/Text.lean) | How the characters of a text become functions and operations |
| [Sem.lean](../AsIf/TPU/HLO/Sem.lean) | What each operation computes in one lane |
| XLA and the TPU | That the program on the device does what the text says. [Tests](hlo.md) are samples |
| The kernel of Lean | |

Both files refuse what they do not know. The result of `run` is then `none`, and no theorem of the
form above can hold. All types of the head of a module have to have the same number of lanes. The
parser accepts two things that MLIR refuses: a result name that a block defines twice, and a
function that a module defines twice, of which the later one counts. Neither is in the two texts.

`Sem.lean` fixes four cases that the specification of StableHLO leaves to the implementation:
sums and products wrap around, a `convert` to fewer bits keeps the low bits, a shift by the width or
more gives 0, or copies of the sign, and a `bitcast_convert` between a signed and an unsigned type
keeps the bits. [The table](hlo.md#assumptions-about-xla) separates direct
tests from uses inside functions. The archived standalone bit-cast test
between signed and unsigned integers ran on the CPU backend only.

**What `Free` leaves open.** `E : Free` is a choice of three results: a quotient by 0, a remainder
by 0, and `gather` with an index outside of its table. The specification leaves the first two to the
implementation. The third one it fixes: it [moves the index into the
table](hlo.md#assumptions-about-xla). The theorems do not need that. They are for every `E`, so no
result of a public function depends on one of the three.

Not trusted: the generator of the text, the commands that make the proofs
([Lift.lean](../AsIf/TPU/HLO/Lift.lean), [Exec.lean](../AsIf/TPU/HLO/Exec.lean)), the tool that
writes the Lean files, and the integer arithmetic of the text.
[Soft64.lean](../AsIf/TPU/HLO/Soft64.lean) and [Soft32.lean](../AsIf/TPU/HLO/Soft32.lean) define
that arithmetic, and `SoftSmall`, `SoftQuotient` and `SoftFused` prove that each operation is the
one that the definitions use, NaN bits included.

## How a proof goes

[`tools/hlo_lean.py`](../tools/hlo_lean.py) copies each function of the text into a command
`hlo_lift` in [Text64](../AsIf/TPU/HLO/Text64) and [Text32](../AsIf/TPU/HLO/Text32). The command
holds the text as Lean data. The kernel evaluates the parser on it. Then the command runs the
function on variables, brings the result and the Lean definition to one normal form, and compares
them. Each step leaves a term that the kernel checks. A call uses the theorem of the function that
it calls. `hlo_library` puts the functions together, and the kernel checks that this is the module
that `run` reads.

The number of steps of some loops depends on the input. The text runs these a constant number of
steps, and a lane that is done keeps its state. The constant is enough for every input:

| Loops | Steps in the text | Theorem |
| --- | --- | --- |
| `fmod`, `fmodf` | 32; 7 | `fmod_steps`, `fmodf_steps` in [Bounds.lean](../AsIf/TPU/HLO/Bounds.lean) |
| the ties of `pow`, `powf` | 34 and 32; 16 and 8 | `pow_tie_steps`, `powf_tie_steps`, same file |
| `tgammaf`, `lgammaf` | 2 and 41; 8 | `tgammaf_steps`, `lgamma_pos_df_steps` in [Bounds32.lean](../AsIf/TPU/HLO/Bounds32.lean) |
| the fraction of E₁, Lambert W | 36 and 16; 4 | `e1e_gt_df_steps`, `lambert_steps` in [BoundsSeries.lean](../AsIf/TPU/HLO/BoundsSeries.lean) |

## The Lean data is the tracked file

```sh
lake build AsIf.TPU.HLO.Text64 AsIf.TPU.HLO.Text32
python3 -B tools/hlo_lean.py check
cd real && lake build AsIfReal.TPU64 AsIfReal.TPU32
```

`check` does not use the Lean files that the tool wrote. It reads the constants of the module from
the build, makes the bytes of a text from them, and compares these with the `.mlir` file. It
writes the statement about each public function again, in full names, and Lean has to accept the
theorem for it with the axioms `propext`, `Classical.choice` and `Quot.sound` alone.

Defects that have to be found, and are:

| Planted | What fails |
| --- | --- |
| one character of an operation, of a constant, of a table in either `.mlir` file | `check`, each time it runs |
| the name of another function in a statement | `check`, each time it runs |
| `multiply` changed to `add` in the search of `cbrt`, in the Lean data | the proof: `text: 2#64 + a1`, `Lean: 2#64 * a1` |
| `xor` changed to `or` in `asif_rsqrt_df_pos`, in the Lean data | the proof: another definition |
| `NE` changed to `EQ` in `asif_mc_rto_add3`, in the Lean data | the proof: another definition |
| `LT` changed to `LE` in the first guess of `cbrt`, in the Lean data | the proof, before it compares |
| `LT` changed to `LE` in the test of a loop, in the Lean data | the parser |

The last two are refusals and not comparisons. The test of an index has the form `index < length`
in these texts, and the command knows no other. The parser knows one form of a loop. A text that
says the same with `LE` would be refused too, although it is right. That is safe: the tool can
fail on a good text, but accepts a wrong one only if a trusted file is wrong.
