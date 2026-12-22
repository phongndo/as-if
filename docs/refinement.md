# Undefined values in the root and quotient folds

[Pass audit](compiler-audit.md) · [Square roots](root.md) · [Quotients](divide.md)

Lean proves the two folds for every defined input. LLVM IR also has `undef`
and poison. A rewrite that reads an input twice can then return a value that
the original could not. This page asks [Alive2](https://github.com/AliveToolkit/alive2)
whether the output of `as-if` for `sqrt(x) < c`, and of `as-if-divide` for
`x / y > c`, refines the original.

No query refuted a fold. For `sqrt(x) < c`, and for the exact `x / y > 1` and its
negation:

* **Binary16, BF16 and binary32** are proved as a whole, with the root or division
  in the formula.
* **Binary64** timed out as a whole, except for one predicate, and is unknown there. Its handling of undefined
  inputs is proved [separately](#undefined-inputs-alone), given the Lean equality on
  defined ones.

The binary32 quotient folds that go through a binary64 product, such as
`x / y >= 1`, stay **unknown** in both forms.

## Setup

`nix develop .#alive` provides [Alive2 at `a68009c9`](../nix/alive2.nix), built
against the LLVM 23.1.5 that the passes use. The [driver](../tests/llvm/refine.py)
asks one question per predicate, type, threshold and shape:

```sh
make plugin
nix develop .#alive --command python3 -B tests/llvm/refine.py --seconds 600 --write out.jsonl
python3 -B tests/llvm/refine.py --read tests/llvm/evidence/refine.jsonl
```

Inputs may be undef or poison. Thresholds are 2, 0.3 and a value above every finite
root for `as-if`, and 1, 0.5 and 0.3 for `as-if-divide`. BF16 root
inputs are `noundef`, because the pass
[declines](compiler-audit.md#bf16-loads-that-llvm-flushes) others. Denormals and rounding are the IEEE defaults. There are no fast-math
flags. Alive2 checks one function at a time and gives each solver call a limit.
A timeout is unknown.

## Results

One run on z on 2026-12-21, 14 queries at a time, 600 s per solver call. The
[record](../tests/llvm/evidence/refine.jsonl) has one line for each of the 610
queries: 501 proved, 63 timed out, 24 declined by the pass, and 22 planted defects,
all refuted. The plugin was built at `7eee4d73`, SHA-256
`b1d9e17f8bad6b7be4165cc6aab845319ef0b6f44b97c69255524b806d3f8068`.

The whole statement, scalar inputs. Roots use all 14 predicates that read the
input, with three thresholds. Quotients use the four predicates that the pass
accepts.

| Format | `sqrt(x)` against `c` | `x / y` against `c` |
|---|---|---|
| Binary16 | 42 proved | 12 proved |
| BF16 | 42 proved, `noundef` inputs | 12 proved |
| Binary32 | 42 proved | 4 proved, 8 unknown |
| Binary64 | 1 proved, 41 unknown | 4 unknown, 8 declined |

The four binary32 quotients are `ogt` and `ule` at 1 and 0.5, which need no wider
product. The one binary64 proof took 581 s, so another run could miss it.

Other shapes, on binary16 and binary32 at one threshold:

| Shape | Roots | Quotient |
|---|---|---|
| Two-lane vector | 6 proved | 2 unknown |
| One operation, compared in each of two loop iterations | 6 proved | 2 proved |
| Input with a second use | 6 proved | 2 proved |

In the loop the pass puts its freeze inside the body, so the two iterations can
choose different values. For library calls that was
[a real fault](compiler-audit.md#one-call-two-loop-observations). Here it is a
refinement, because an undef operand already lets each use of the root differ.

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
| Binary32 | 42 proved | 42 proved | 4 proved, 8 unknown | 12 proved |
| Binary64 | 42 proved | 42 proved | 4 proved, 8 declined | 4 proved, 8 declined |

The eight unknown cases are the same as above. The product stays in the formula
there. The same code shape is proved in binary16 and BF16, which is not a proof for
binary32.

This relies on the Lean proof, on the parser that reflects the IR into it, and on
the short argument above, which is not formalized.

## Wrong versions that are refuted

A check that accepts everything would also print the tables above. Each planted
defect must give a counterexample, and all 22 did:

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

## Limits

* Thresholds are the listed constants, not all constants. The [Lean check](root.md#llvm-23-pass-and-translation-check)
  covers 18 root thresholds per format.
* `as-if-fma`, `as-if-divide-fma`, `as-if-divide-bits`, `as-if-divide-difference`
  and `as-if-cuts` were not checked.
* This is about IR. LLVM's lowering has [its own faults](compiler-audit.md).
