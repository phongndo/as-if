# Undefined values in the LLVM passes

[Pass audit](compiler-audit.md) · [Square roots](root.md) · [Quotients](divide.md) · [Chains](chains.md)

The Lean equations for the comparisons cover defined words. LLVM IR also
has `undef` and poison. A rewrite that reads an input twice can then return
a value that the original could not. This page asks [Alive2](https://github.com/AliveToolkit/alive2)
whether the output of a pass refines the original.

For an example where each defined comparison is correct but the loop
can still return an impossible bit, see [choice sharing](choice-sharing.md).
That model asks which observations need one source witness. The solver
experiments here concern the concrete IR at the listed constants.

Neither solver refuted an unmodified fold in the tested fixtures.

* **`as-if` and `as-if-cuts`** are proved as a whole in binary16, BF16, binary32 and
  binary64, with the arithmetic in the formula. BF16 inputs are `noundef`.
* **`as-if-divide`** has five unknown binary32 queries at 0.3. Three concern
  whole functions and two concern [individual choices](#undefined-inputs-alone).
  The pass declines 8 of the 12 binary64 comparisons.
* **`as-if-fma`, `as-if-divide-fma`, `as-if-divide-bits`, `as-if-divide-difference`** are
  **unknown** as a whole. For the scalar fixtures, a [separate check](#passes-with-a-fused-operation)
  combines a proof about frozen operand choices with a masked solver query.
* **`as-if-bfone`, `as-if-bfpack`** each pass a poison check on an eight-lane
  fixture. The whole-function queries on finite inputs remain unknown.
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

Of the first driver's 626 queries, 559 were proved, 24 declined by the pass
and 5 left unknown. The other 38 were planted defects, all refuted.

The whole statement, scalar inputs. Roots use all 14 predicates that read the
input, with three thresholds. Quotients use the four predicates that the pass
accepts.

| Format | `sqrt(x)` against `c` | `x / y` against `c` |
|---|---|---|
| Binary16 | 42 proved | 12 proved |
| BF16 | 42 proved, `noundef` inputs | 12 proved |
| Binary32 | 42 proved | 9 proved, 3 unknown |
| Binary64 | 42 proved | 4 proved, 8 declined |

Bitwuzla proved all 42 binary64 root comparisons, including 41 where z3
timed out, and all four accepted binary64 quotient comparisons. Of the
four binary32 quotient comparisons at 0.3, Bitwuzla proved only `oge`.
Both solvers timed out on `ogt`, `ult` and `ule`.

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
simple scalar source expressions here read each input once. A
poison operand makes these strict source results poison. With an
unrestricted `undef` input, separate uses can make separate choices.
Check any constraints from a surrounding freeze, another use or a
shared producer before applying this reasoning to a different program.
Two questions remain. Both omit the root and the division.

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
the argument above about independent uses. The [fused comparison proof](#a-witness-for-the-whole-answer)
below treats one returned bit under an explicit model of operand choices.

## The other passes

The [second driver](../tests/llvm/refine_passes.py) asks 494 queries.
Combining its two [records](#results) gives 391 proofs, 25 refutations
and 78 unknowns. Of the unknowns, 72 concern the unmodified pass output
and six concern planted defects. The totals include eight pairs of
[fixed-input checks](#wrong-versions-that-are-refuted), one proof and
one refutation per pair. The table excludes those pairs and all other
planted defects.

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

For the [BF16 FMA passes](../tests/llvm/refine_passes.py), the whole queries
use finite `noundef` arguments because Alive2 allows NaN results that the
x86 rules exclude. Both passes have a scalar query. The packed pass also
has a query returning the first two lanes of an eight-lane FMA. Each
poison query instead checks all eight lanes with unrestricted arguments.

### Passes with a fused operation

A check for poison alone can miss a wrong answer. For example, consider

$$
\sqrt{\mathtt{undef}} \le -1
$$

with an ordered comparison. Every real square root is nonnegative and
an unordered result fails. Now change the target to freeze the argument
twice. Use zero to check validity and negative infinity in the residual.
Both choices are defined. The changed expression returns true.

The [input rules](https://llvm.org/docs/LangRef.html#freeze-instruction)
matter here. A single `freeze` of an unconstrained `undef` or poison
can choose any word. Its uses share that word. Two distinct freezes
can disagree. See also the [LLVM guide to undefined behavior](https://llvm.org/docs/UndefinedBehavior.html).
For this study a comparison observes one returned bit at one invocation
of a pure scalar function. Inputs have distinct argument roles. The
reference uses strict arithmetic, nearest-even rounding and gradual
underflow. There are no fast-math flags, traps or observable status flags.

#### A witness for the whole answer

Let $a,b$ be the two target choices. Write $T(a,b)$ for the target
expression and $S(x,y,z)$ for the strict source, with $z$ the second
occurrence of `x` in `x / (y - x)`. Other sources ignore $z$.

[`Frozen.once`](../AsIf/Semantics/Frozen.lean) proves both directions
of the following equivalence in this model.

* For every pair of fixed, undefined or poison operands, each defined
  target result is permitted by the source.
* For all defined words $a,b$, $T(a,b)=S(a,b,a)$.

For sufficiency choose $a$ at **both** source reads of `x`. The other
source executions can disagree. A poison input to this strict source
admits either defined result. For necessity fix both input words. They
force the same choices on both sides. The
[postprocessing theorem](../AsIf/Semantics/Observation.lean) transports
the witness to any deterministic use of the returned bit.

A context can restrict joint choices. In that case use `Frozen.resolve`
and show that the proposed tuple is legal for that context. For example,
a fixed result of an earlier freeze cannot be chosen anew. If a caller
observes several executions together, apply [refinement](methodology.md#when-more-than-one-result-is-legal)
to the entire trace. [A pair of individually correct loop comparisons](choice-sharing.md)
can fail that stronger test.

#### Follow one IR module through both checks

For a new acquisition the [driver](../tests/llvm/frozen_record.py) checks
the revision and hashes the plugin, `opt`, Alive2 and generator sources
before producing the IR, after producing it and after solving. It runs the plugin and `instnamer`
on the [solver inputs](../tests/llvm/refine_passes.py). It retains a digest
of the input, unmasked output and both masked solver modules together.
One path asks Alive2 whether the masked result refines constant zero.
Masking the returned bit with zero preserves poison and hides its value.
The other path [reflects](../tests/llvm/frozen.py) the unmasked expression
into Lean. It checks the source operands, parameter attributes, constants
and read sites before applying the equation above.

A [separate run](../tests/llvm/evidence/frozen.json) asked 144 masked
queries on a Ryzen 9 9950X with LLVM 23.1.5 and the [pinned Alive2](../nix/alive2.nix).
Each z3 call had a 60 second limit. The 68 original scalar comparisons and all
68 versions with a second freeze passed the poison check. The solver
refuted all eight controls. For each pass one control added `nnan` and
another removed one `freeze`. These results leave the earlier
whole-function queries open.

| Scalar pass | [Original proofs](../tests/llvm/AuditFrozen.lean) | Source shape |
| --- | ---: | --- |
| `as-if-fma` | 12 | Dynamic binary32 and binary64 roots |
| `as-if-divide-difference` | 24 | Sixteen direct comparisons and eight with extension to binary64 |
| `as-if-divide-fma` | 16 | Binary32 and binary64 at 0.3 and 2 |
| `as-if-divide-bits` | 16 | The same tests with integer scaling |

Matching case names is insufficient. A different threshold can change
the last accepted word. An extra `noundef` can exclude the execution at
issue. For an inclusive comparison, take the predecessor of the **actual**
comparison constant at its comparison width. The
[generator](../tests/llvm/frozen.py) requires the original scalar source
text to match its interpretation. For each case the checker rejects
strengthening either argument and duplicating a live freeze. The
[LLVM verifier](../tests/llvm/frozen.py) accepts all 204 edits as IR.

The [Lean audit](../tests/llvm/AuditFrozen.lean) reconstructs each source
function and its NaN hypotheses independently. For the 32 residual
proofs and the four witness evaluations below, it derives the intended
split from the original target with all three operands free. Two
witnesses reuse residual cases, so this covers 34 distinct splits.
The other 34 have structural and poison checks only. Changing
`S(x,y,z)` to `S(x,y,x)` illustrates why checking the source matters. The diagonal
equation still holds, but the claim silently changes the permitted reads.
[Five altered theorems](../tests/llvm/frozen_controls.py) must compile
without warnings and fail the audit for the expected reason. They change
the read, add an impossible hypothesis, substitute `true = true`, change
the witness or erase the effect of the split.

#### When a second freeze changes the result

[Lean checks the impossible source answers](../AsIf/Optimizations/FrozenComparisons.lean)
and [evaluates the four changed expressions](../tests/llvm/frozen.py).
These examples use binary32. `ogt` means ordered greater than.

| Comparison | Independent target choices | Why true is impossible at the source |
| --- | --- | --- |
| `sqrt(x) ole −1` | `x = −∞` in the residual and `+0` in the validity test | Every `x` fails |
| `+0 / (y − +0) ogt ½` | `y = −1` in the fused operation and `+1` in the direction test | A zero numerator gives a zero or NaN, for every `y` |
| `1 / y ogt 0.3f`, each residual strategy | Positive sign from `+∞` and magnitude from `−1` | For $y\in\{-1,+\infty\}$ both source answers are false |

The restriction in the last row is essential. If `y` is unrestricted
the mixed word `+1` is itself a legal choice. For both residual
strategies, [`Frozen.fields`](../AsIf/Semantics/Frozen.lean) reconstructs
a denominator from the two reads. On a fixed input the two fields give
that input back. The [audit](../tests/llvm/AuditFrozen.lean) requires
32 further proofs for the reflected split versions. In this model all
32 preserve the bit with unrestricted `undef`. The structural test
rejects splitting in all four passes by design. A rejection diagnoses a
change of implementation that needs its own justification.

Run these commands in the [pinned shell](running.md). The first checks
the archive offline. The second regenerates every module, matches the IR
digests and runs the proof audit and fresh kernel replay. The last line
repeats the masked solver experiment in the Alive2 shell. To record a
revision, build the plugin in a clean checkout and keep its sources and
the generator unchanged.

```sh
python3 -BO tests/llvm/frozen_record.py
make frozen-proof
nix develop .#alive --command python3 -BO tests/llvm/frozen_record.py --write build/frozen.json
```

The proof depends on the [root](../tests/llvm/dynamic.py),
[division](../tests/llvm/divide.py) and [difference](../tests/llvm/difference.py)
parsers, agreement with LLVM on permitted choices and floating-point
semantics, and the NaN hypotheses of the generated theorems. The parser
models each operation by a word expression. Lean checks that expression.
Alive2 separately checks the masked IR. The whole-function solver queries
above remain unknown. There is no result here about arbitrary vectors,
loops, aliasing of operand roles, lowering or execution time.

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
`cut₁ < x ≤ cut₂` may choose different values. For an unrestricted `undef` denominator, the sign of one choice
and the magnitude of another always form a valid word. A restricted
operand set can break that argument. The
[splice criterion](../AsIf/Semantics/Frozen.lean) states exactly which
sets are closed under that recombination for every Boolean consumer.

For the [second driver](#the-other-passes), the solvers refuted all 10
poison-only defects and 7 of the 13 whole-function defects. The six
remaining whole-function queries were unknown. Each has a fixed input
that exposes the defect.

| Pass | Defect | Refuted at |
|---|---|---|
| `as-if-divide-difference` | Coefficient 2 for 3 | `x = 2`, `y = 5`, threshold ½ |
| `as-if-divide-difference` | `≥` for `>` in the sign test | `x = y = 1` |
| `as-if-divide-bits` | `≥` for `>` | `x = y = 0` |
| `as-if-fma`, binary64 | No guard for negative `x` | `x = −1`, `y = 1` |
| `as-if-bfone` | Exponent gap too small | `3f81 × 3fff + 3880` |
| `as-if-bfpack` | Exponent gap too small | the same in lane 0 |

Both solvers refuted all six altered functions at the listed inputs and
proved the corresponding unmodified functions there. The driver also
checked two such pairs for defects already refuted without fixing the
inputs. These hand-picked witnesses settle the individual counterexamples.
An unforeseen defect could remain undetected when a query is unknown.

## Limits

* Thresholds are the listed constants, not all constants. The [Lean check](root.md#llvm-23-pass-and-translation-check)
  covers 18 root thresholds per format.
* For the four fused comparison passes and two BF16 FMA passes,
  [z3](../tests/llvm/evidence/refine-passes.jsonl) reported 76 timeouts,
  one memory failure and three refutations on 80 whole-function queries
  before fixing inputs. All three refutations concerned planted defects.
* `as-if-up-inverse` has no check of undefined values.
* This is about IR. LLVM's lowering has [its own faults](compiler-audit.md).
