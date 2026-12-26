# Undefined values in the LLVM passes

[Pass audit](compiler-audit.md) · [Square roots](root.md) · [Quotients](divide.md) · [Chains](chains.md)

Lean proves the folds for every defined input. LLVM IR also has `undef`
and poison. A rewrite that reads an input twice can then return a value that
the original could not. This page asks [Alive2](https://github.com/AliveToolkit/alive2)
whether the output of a pass refines the original.

For an example where each defined comparison is correct but the loop
can still return an impossible bit, see [choice sharing](choice-sharing.md).
That model asks which observations need one source witness. The solver
experiments here concern the concrete IR at the listed constants.

No query refuted a fold. At the listed constants:

* **`as-if` and `as-if-cuts`** are proved as a whole in binary16, BF16, binary32 and
  binary64, with the arithmetic in the formula. BF16 inputs are `noundef`.
* **`as-if-divide`** is proved except for five binary32 queries at 0.3, which are unknown.
  The pass declines 8 of the 12 binary64 comparisons.
* **`as-if-fma`, `as-if-divide-fma`, `as-if-divide-bits`, `as-if-divide-difference`** are
  **unknown** as a whole. Their handling of poison and undef is settled
  [separately](#passes-with-a-fused-operation), given the Lean equality on defined inputs.
* **`as-if-bfone`, `as-if-bfpack`** never create poison. Their values are unknown here.
* **`as-if-up-inverse`** cannot be checked. Alive2 has no model of its x86 intrinsics.

## Setup

`nix develop .#alive` provides [Alive2 at `a68009c9`](../nix/alive2.nix), built
against the LLVM 23.1.5 that the passes use, with z3 5.4.1, and Bitwuzla 0.9.1. One
driver covers [`as-if` and `as-if-divide`](../tests/llvm/refine.py), another
[the other passes](../tests/llvm/refine_passes.py):

```sh
make plugin
nix develop .#alive --command python3 -B tests/llvm/refine.py --seconds 600 --write out.jsonl
nix develop .#alive --command python3 -B tests/llvm/refine_passes.py --solver bitwuzla --write more.jsonl
make evidence-records
```

With `--solver bitwuzla`, Alive2 writes its proof obligations as SMT-LIB files and
Bitwuzla decides each one. It cannot read obligations that use `fp.to_ieee_bv`, a z3
function. Those stay unknown, as does any query whose IR calls a function that Alive2
does not model. The last command reads the records of both solvers together. A query
counts as settled if either solver settled it, and two different answers are an error.

Inputs may be undef or poison. Thresholds are 2, 0.3 and a value above every finite
root for `as-if`, 1, 0.5 and 0.3 for `as-if-divide`, and 0.3 and 2 for the two fused
quotient passes. `as-if-cuts` and `as-if-divide-difference` use the constants of their Lean
checks. BF16 root inputs are `noundef`, because the pass
[declines](compiler-audit.md#bf16-loads-that-llvm-flushes) others. Denormals and rounding are
the IEEE defaults. There are no fast-math flags. Alive2 checks one function at a time and gives each solver call a limit.
A timeout is unknown.

## Results

| Record | Solver and host | Limit | Lines |
|---|---|---|---|
| [`refine`](../tests/llvm/evidence/refine.jsonl) | z3 on z, 14 at a time, 2026-12-21 | 600 s | 610 |
| [`refine-shapes`](../tests/llvm/evidence/refine-shapes.jsonl) | z3 on an M4 Max, 6 at a time | 400 s | 24 |
| [`refine-bitwuzla`](../tests/llvm/evidence/refine-bitwuzla.jsonl) | Bitwuzla on the M4 Max | 180 to 1800 s | 548 |
| [`refine-passes`](../tests/llvm/evidence/refine-passes.jsonl) | z3 on the M4 Max | 60 to 600 s | 494 |
| [`refine-passes-bitwuzla`](../tests/llvm/evidence/refine-passes-bitwuzla.jsonl) | Bitwuzla on the M4 Max | 180 to 400 s | 494 |

The limit is per solver call. The plugin of the first record was built at `7eee4d73`,
SHA-256 `b1d9e17f8bad6b7be4165cc6aab845319ef0b6f44b97c69255524b806d3f8068`, and that of
the others on the M4 Max at `e417d981`, SHA-256
`88ac7d581abf30bc4c8cfaab4468eb9590893e7d0ed815412e58953be5aa26ec`. Between the two only
the BF16 FMA passes changed. The solvers never disagreed.

The first driver asks 626 queries: 559 proved, 24 declined by the pass, 5 unknown, and
38 planted defects, all refuted.

The whole statement, scalar inputs. Roots use all 14 predicates that read the
input, with three thresholds. Quotients use the four predicates that the pass
accepts.

| Format | `sqrt(x)` against `c` | `x / y` against `c` |
|---|---|---|
| Binary16 | 42 proved | 12 proved |
| BF16 | 42 proved, `noundef` inputs | 12 proved |
| Binary32 | 42 proved | 9 proved, 3 unknown |
| Binary64 | 42 proved | 4 proved, 8 declined |

Bitwuzla settled 41 of the 42 binary64 roots, all four binary64 quotients and the binary32
quotients that go through a binary64 product. Unknown are `ogt`, `ult` and `ule` at 0.3.

Other shapes, on binary16 and binary32 at one threshold:

| Shape | Roots | Quotient |
|---|---|---|
| Two-lane vector | 6 proved | 2 proved |
| One operation, compared in each of two loop iterations | 6 proved | 2 proved |
| Input with a second use | 6 proved | 2 proved |

In the loop the pass puts its freeze inside the body, so the two iterations can
choose different values. For library calls that was
[a real fault](compiler-audit.md#one-call-two-loop-observations). Here it is a
refinement, because an undef operand already lets each use of the root differ.

An earlier form of the loop returned the exclusive or of the two comparisons. For a
defined input that is false whatever the comparison is, so it accepted a wrong `<` for
`≤`. The loop now returns both bits and refutes it. The reader skips the eight old lines.

## Undefined inputs alone

The hard part of a query is the root or the division, and Lean has already
removed it. The pass output equals the source on defined words
([roots](../tests/llvm/roots.py), [quotients](../tests/llvm/divide.py)), and the
source reads each input once. If an input is poison, so is the source result, and
anything refines it. If an input is undef, each use of the result may see another
choice of input, so the uses are independent. Two questions remain, and neither
contains a root or a division:

* `choice`: for one use of the result, is every bit that the output can give
  also given by the output on *one* choice of each input?
* `poison`: is the output poison only if an input is?

| Format | Roots, `choice` | Roots, `poison` | Quotients, `choice` | Quotients, `poison` |
|---|---|---|---|---|
| Binary16 | 42 proved | 42 proved | 12 proved | 12 proved |
| BF16 | not asked | not asked | 12 proved | 12 proved |
| Binary32 | 42 proved | 42 proved | 10 proved, 2 unknown | 12 proved |
| Binary64 | 42 proved | 42 proved | 4 proved, 8 declined | 4 proved, 8 declined |

The unknown cases are `ogt` and `ule` at 0.3. The product stays in the formula there.

This relies on the Lean proof, on the parser that reflects the IR into it, and on
the short argument above, which is not formalized.

## The other passes

The second driver asks 494 queries: 391 proved, 72 unknown, and 31 planted defects. Eight of
the proofs and eight of the defects are the [fixed inputs](#wrong-versions-that-are-refuted)
below.

| Pass | Whole queries | Poison alone |
|---|---|---|
| `as-if-cuts`, 18 to 20 chains per format | 301 proved | in the whole query |
| `as-if-cuts`, compared in two loop iterations | 12 proved | in the whole query |
| `as-if-divide-difference` | 24 unknown | 24 proved |
| `as-if-divide-fma` | 16 unknown | 16 proved |
| `as-if-divide-bits` | 16 unknown | 16 proved |
| `as-if-fma` | 12 unknown | 12 proved |
| `as-if-bfone` | 1 unknown | 1 proved |
| `as-if-bfpack` | 2 unknown | 1 proved |
| `as-if-up-inverse` | 1 unknown | not asked |

The whole BF16 queries assume finite inputs, because Alive2 lets an operation return any
NaN and these passes rely on the NaNs of x86.

### Passes with a fused operation

`poison` asks whether the output can be poison at all, for every input, poison ones
included. The result is masked to zero, so no arithmetic remains in the formula.

These passes freeze each input once and read only the frozen value. The reflection tests
([`dynamic.py`](../tests/llvm/dynamic.py), [`divide.py`](../tests/llvm/divide.py),
[`difference.py`](../tests/llvm/difference.py)) reject IR that does not. An undef input is
then one defined choice, which the source could make too, and Lean's equality on defined
words applies. An output that is never poison refines a poison result. As above, this
argument is not formalized.

### Intrinsics that Alive2 does not model

`as-if-up-inverse` emits `rcp14`, `vfmadd` with a rounding mode and `fixupimm`. Alive2
treats each as an unknown function. Even with the input fixed to 4 it proves nothing,
and says so only after solving. The driver would have read Bitwuzla's answer to the
remaining obligation as a refutation, so it now reports such a query as unknown. The
evidence for this pass is `make up-inverse-full`, which runs every input
([study](staged-root.md)).

## Wrong versions that are refuted

A check that accepts everything would also print the tables above. Each planted defect
must give a counterexample. For `as-if` and `as-if-divide`:

| Defect | Example from Alive2 |
|---|---|
| Drop the freeze of `x` in `sqrt(x) == c`, `c` too large to be a root | `x = undef`: the source is false, the target true |
| Use `<` for `≤` at the cut | A defined `x` at the cut |
| Drop the test `x ≥ 0` | A negative `x` |
| Use `≥` for `>` in the quotient | `x = undef`, `y = -∞`: the source is false, the target true for infinite `x` |
| Drop the sign that moves from `y` to `x` | `x = 0x0001`, `y = -0.0` in binary16 |
| Add `nnan` to the final comparison | A NaN input gives poison |

The first is the reason for the freeze. Without it the two comparisons of
`cut₁ < x ≤ cut₂` may choose different values. The freeze of `y` in the quotient
is different: the sign of one choice and the magnitude of another always form a
third valid choice, so no query here needs it.

In the other passes, the whole query refutes 17 of the 23 planted defects. For **six**
neither solver finds a counterexample within its limit:

| Pass | Defect | Refuted at |
|---|---|---|
| `as-if-divide-difference` | Coefficient 2 for 3 | `x = 2`, `y = 5`, threshold ½ |
| `as-if-divide-difference` | `≥` for `>` in the sign test | `x = y = 1` |
| `as-if-divide-bits` | `≥` for `>` | `x = y = 0` |
| `as-if-fma`, binary64 | No guard for negative `x` | `x = −1`, `y = 1` |
| `as-if-bfone` | Exponent gap too small | `3f81 × 3fff + 3880` |
| `as-if-bfpack` | Exponent gap too small | the same in lane 0 |

A refinement holds at each input, so one counterexample refutes the pass. Both solvers
refute all six at that input, and prove the output without the defect there. The inputs
were chosen by hand. An unforeseen defect of this kind would show as a timeout, so for
these passes the evidence is the Lean check.

## Limits

* Thresholds are the listed constants, not all constants. The [Lean check](root.md#llvm-23-pass-and-translation-check)
  covers 18 root thresholds per format.
* The whole statement is unknown for the six passes marked so above. More time did not
  help: 81 of these queries ran for 600 s, and z3 settled two, both planted defects.
* `as-if-up-inverse` has no check of undefined values.
* This is about IR. LLVM's lowering has [its own faults](compiler-audit.md).
