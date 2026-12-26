# LLVM pass audit

[Review](review.md) · [Claim register](claim-register.md)

This page records the known failures of the experimental passes, with a small
reproducer and the present limit. All runs use LLVM 23.1.5 on z.

| Failure | Kind | Status |
|---|---|---|
| [A libm-like name taken as a numerical contract](#calls-recognized-by-name) | Wrong answer | Passes now need an explicit marker |
| [NaN thresholds and `fcmp true`](#nan-thresholds-and-unconditional-truth) | Wrong answer | Fixed |
| [One call observed twice in a loop](#one-call-two-loop-observations) | Invalid refinement | Fixed |
| [Frozen BF16 loads](#bf16-loads-that-llvm-flushes) | Wrong answer, caused by LLVM lowering | Restricted rewrites, stock errors remain |
| [512-bit vectors not legal for the function](#512-bit-vectors-that-the-target-splits) | `llc` abort | Fixed for the tested targets |
| [Software floating point](#software-floating-point-target-selection) | `llc` abort | Passes decline |
| [Three test references](#three-failures-in-native-test-references) | Wrong oracle | Fixed |

Lean checks reflected expressions on defined lanes. The [Alive2
records](refinement.md) distinguish proved IR pairs, rejected rewrites,
counterexamples and unknown queries. Some proofs cover poison only.
The assumptions about undefined operands and the constant or predicate
in each query matter. Matching, optimization order and instruction
selection have separate tests.

The earlier arithmetic fuzzing log was not retained. `make math-contracts`
checks the [opt-in boundary](../tests/llvm/adversarial/contracts.py)
and `make llvm-lowering` checks [rewrite selection and code
generation](../tests/llvm/lowering.py). To establish an arithmetic
result for a new case, verify that the rewrite ran and compare its
outputs to an independent reference. The [untransformed
control](#three-failures-in-native-test-references) below shows why.

## Calls recognized by name

Thirty-five pipelines match library functions by name. At `75a79f76` they
accepted any function with a matching name. Three programs then changed
meaning. Run each with `as-if-century` or `as-if-explog` before `default<O3>`.

* [Name collision](../tests/llvm/adversarial/shadow.ll). An internal `sechf` that
  returns 2 satisfies `sechf(0) > 1`. The pass used the range of the real
  sech and folded the comparison to false.
* [Progress](../tests/llvm/adversarial/progress.ll). The callee uses no
  memory and never returns. Neither `mustprogress` nor `willreturn` is
  present. The original program loops forever. With the pass, main returns 0.
* [Library binding](../tests/llvm/adversarial/libm.ll). The function is the
  real `expf`, declared `nounwind willreturn memory(none)`. With glibc 2.44
  on z, `expf(0x3f8f54eb)` returns `0x40441b7a`. [Arb](math-audit.md) bounds
  the real value between 3.06417691699654380876936027 and
  3.06417691699654380876936028, which rounds to `0x40441b79`. An equality
  test against the library word is true for the call and for
  `llvm.exp.f32`. The pass replaced both by false. LLVM defines
  [exp](https://llvm.org/docs/LangRef.html#llvm-exp-intrinsic) by reference
  to the corresponding libm. Correct rounding is an additional assumption.

Reproduce the last one with this [driver](../tests/llvm/adversarial/libm.c)
and the plugin built at `75a79f76`:

```sh
for pipeline in 'default<O3>' 'function(as-if-explog),default<O3>'; do
  opt -load-pass-plugin=build/AsIf.so -passes="$pipeline" -verify-each -S \
    tests/llvm/adversarial/libm.ll -o build/libm.ll
  clang -Wno-override-module -O2 -fno-builtin -fno-lto \
    tests/llvm/adversarial/libm.c build/libm.ll -lm -o build/libm
  ./build/libm
done
```

`python3 -B tests/llvm/adversarial/contracts.py --historical` runs
[one positive and several perturbed fixtures](../tests/llvm/adversarial/contracts.py)
for each pipeline. With the old binary these numbers of pipelines still
changed the predicate:

| Perturbation | Families |
|---|---:|
| Missing numerical contract, or unknown version | 35 each |
| Convergent | 35 |
| No nounwind, or no willreturn | 31 each |
| nobuiltin, strict caller, strict call, fpmath metadata, deopt bundle, or non-IEEE denormals | 25 each |
| Shared result | 19 |
| Read-only memory, or contract flag on the comparison | 6 each |
| Unrestricted memory, or contract flag on the call | 0 each |

These are policy differences from a conservative control. Some of the
perturbed attributes allow refinement. The table alone does not show a
miscompilation, and one function per family cannot cover its other members.

## Opt-in boundary for numerical calls

[The shared check](../llvm/MathContract.h) rejects unmarked
libm declarations, library-like LLVM intrinsics and arbitrary user
symbols. It treats the ordinary `llvm.sqrt` and `llvm.fabs` operations
separately. A producer can make the following assertion on a call or
its declaration.

```llvm
declare float @as_if_softplusf_cr(float) nounwind willreturn memory(none) "as-if-math"="rne-v1"
```

This string has meaning **only to this plugin**. It is a trusted
assertion that all of the following hold on the executions of interest.

* All possible bindings, including interposition and lowering after
  optimization, compute the stated operation at that precision. The
  comparison sees the correctly rounded result in round-to-nearest,
  ties-to-even, with gradual underflow. Compositions such as reciprocal
  of sqrt round at each specified operation. The as-if extensions use
  the domains, infinities and zero signs of the [math contracts](math-audit.md).
  For hypot any infinite operand dominates a NaN, including a signaling
  NaN. Otherwise a NaN argument gives an unordered result. A platform
  with different special-value behavior needs input restrictions.
* No observation depends on evaluating the call, its position, traps,
  FP status flags, errno, signgam, synchronization, or a NaN payload.
  There is no change in the floating-point environment. The only
  observation of the result here is the comparison bit.
* The host evaluating cuts has the required IEEE behavior. The build
  disables contraction and fast math. The check inspects the host
  rounding mode and, on SSE hosts, the MXCSR rounding and flush bits.
  These checks alone cannot certify a host math implementation.

The implementation also requires a single-use direct call to a
non-variadic declaration with the ordinary calling convention, matching
operand and result types, `memory(none)`, `willreturn` and `nounwind`.
It rejects bundles, convergence, strict FP, fast-math flags,
`!fpmath` on the call, `nobuiltin`, non-IEEE denormal modes and
interposable linkage as classified by LLVM. Those filters cannot check
the numerical assertion, including dynamic symbol binding. New
comparisons share a frozen input when a single source use would
otherwise be duplicated. An unconstrained `x*x` does not establish
nonnegativity for lgamma.

For controlled fixtures and historical experiments the explicit flag
`-as-if-assume-math-contract` supplies the same assertion module-wide
for unmarked calls. An explicit unknown version still fails closed.
The make variable `MATH_OPT` selects this mode. The assumption is
**unjustified for a general system libm**, so a speedup measured this way
is not a speedup at equal semantics. Avoid the flag for ordinary code.

`make math-contracts` replays the three programs above and the refusal
matrix. It also checks declaration tags, explicit overrides, runtime
thresholds, undefined inputs, poison, an existing freeze and cross-block
uses. Each pipeline must still remove its positive call. These tests cover
admission and IR structure. Numerical cut correctness is separate.

## NaN thresholds and unconditional truth

At `75a79f76` four folds in [nan.ll](../tests/llvm/adversarial/nan.ll) were
wrong for any implementation of the called function. The five returns should
be false, true, true, true, true. The passes gave true, false, false, false,
true.

* An ordered greater-than comparison with a NaN threshold must be false.
  The trigamma pipeline passed NaN into a monotone range search for
  log Φ, exprel and log erfc. Both less-than and less-or-equal are false
  there, which the search read as greater-than.
* Bessel I, Bessel K and logit used LLVM's `isUnordered` to fold a NaN
  threshold. This excludes `fcmp true`, which is true for a NaN operand.
* `as-if-century` left an unused `fabs` before declining `fcmp true`.

The matchers now handle unconditional predicates and NaN thresholds before
building IR. The fixtures are part of `make math-contracts`. `as-if-hypot`
also inserted [two dead freezes](../tests/llvm/adversarial/hypot-noop.ll)
before declining a negative threshold and reported no change. That is fixed.

### Sampled comparison grid

`make math-preimages` compares masks with one bit per LLVM predicate. Before
the fix 36,890 of 5,501,876 masks were wrong, concentrated in the NaN cases
above. Repeated inputs at one threshold are not independent failures. With
the fix all 5,501,876 masks agree at O0 and O3.

The [generator](../tests/llvm/adversarial/predicates.py) covers 34 pipelines.
Each predicate has its own single-use call, with alternating operand orders.
The pass runs before generic optimization, and `llc` lowers the result.
There are 239,212 input and reference pairs (SHA-256
`a5a3b75b7db1b62aff3f0c8eaa634abfc35e84f2bf8526e38db619b309eb97c0`)
and 23 threshold words per expression. The inputs include every binary
exponent, neighbors of representative constants and words mined heuristically
from the emitted IR. 30,388 of 31,280 original call sites disappeared.

The [driver](../tests/llvm/adversarial/predicates.c) compares with the
[Arb reference](math-audit.md) or the specific staged arithmetic. For the
reciprocal of sqrt the reference is host `1.0f / sqrtf(x)`, which can share
a lowering with untranslated code. The lgamma expression is lgamma(abs(x)).
These are sampled binary32 comparisons. They do not cover all thresholds,
binary64, other library implementations or the hypot pipeline.

### Two- and three-dimensional norms

The hypot pipeline has its own check, `make hypot-preimages`. An independent
[integer square-root oracle](../tests/oracle/norms.py) gives the expected
comparison. Calls the pass retains are renamed to a private
[MPFR reference](../tests/oracle/hypot_ref.c), so the test never depends on
the host libm. The MPFR reference forms the exact sum of up to three
binary64 squares at 4,224 bits and rounds the square root from both sides.
Both references follow the project rule for infinity and signaling NaNs.

[The probes](../tests/oracle/hypot_ir.py) include eight ordered and
unordered inequalities with both operand orders, binary32 and binary64,
two-dimensional runtime thresholds, three-dimensional constant thresholds,
all six permutations of a triple, branch-only uses and the ends of the
guarded exponent bands. All 407,970 eight-bit masks matched at O0 and O3
(SHA-256 of records
`842c90b85cb629affe238c52324916e3a6b01e98fc5b7ddf8351c5f63d12d6e4`).
Missing, truncated, overlong and bit-corrupted streams are rejected. This
is a sampled test under an explicit binding. A plain `hypot3f` symbol
promises none of these rounding semantics.

## One call, two loop observations

At `68bde2d5` the first repair was itself invalid. The [two-iteration
fixture](../tests/llvm/adversarial/loop-freeze.ll) passes an unstable
selection of 0 or 2 to one call that returns a defined value. Both
comparisons must observe the same result, so their XOR must be false. The
pass deleted the call in the preheader and inserted a freeze inside the
loop. After unrolling, the [freeze rule](https://llvm.org/docs/LangRef.html#freeze-instruction)
permits two independent choices. Since sech(0) is above 0.5 and sech(2) is
below it, true became possible. No rounding boundary is involved.

[Choice sharing](choice-sharing.md) checks the generated arithmetic at
both inputs and gives a Lean proof for the returned XOR. The theorem
assumes the two defined choices above. It leaves the correspondence to
the actual IR and its dynamic uses to this audit.

```sh
opt -load-pass-plugin=build/AsIf.so -verify-each -S \
    -passes='as-if-century,loop-unroll<full-unroll-max=2>' \
    tests/llvm/adversarial/loop-freeze.ll -o -
```

The old output contains both `%asif.input` and `%asif.input.1`. This is a
counterexample to IR refinement. No backend was seen to return true.

The gate now declines a named math rewrite when an operand can be unstable
and the matched chain up to the comparison crosses a basic-block boundary
or a phi. Operands that LLVM proves defined remain eligible. `make
math-contracts` checks both directions for all named pipelines. The
arithmetic passes [`as-if`](root.md) and [`as-if-cuts`](chains.md) can also
move a freeze into a loop. An undef operand lets the arithmetic result
differ at each use. [Alive2 proves](refinement.md#results) that `as-if` is a refinement
there for two iterations in binary16 and binary32, and so is `as-if-cuts` for the
tested chains.

## BF16 loads that LLVM flushes

On targets with `avx512bf16`, LLVM can lower a `freeze` of a loaded
`bfloat` through `VCVTNEPS2BF16`. That instruction flushes subnormals, so
the defined input bits change. Neither function below contains arithmetic,
and both pass the IR verifier.

```llvm
define i1 @cmp(ptr %p) {
  %x = load bfloat, ptr %p, align 2
  %y = freeze bfloat %x
  %r = fcmp ogt bfloat %y, 0.0
  ret i1 %r
}

define i16 @bits(ptr %p) {
  %x = load <1 x bfloat>, ptr %p, align 2
  %i = bitcast <1 x bfloat> %x to <1 x i16>
  %f = freeze <1 x i16> %i
  %r = extractelement <1 x i16> %f, i32 0
  ret i16 %r
}
```

With `llc -O2 -mcpu=znver5`, `cmp` returns false for all 127 positive
subnormals. Without its freeze it is correct. `bits` changes 380 of the
65,536 words: 254 subnormals flush and 126 signaling NaNs become quiet.
With `-mcpu=znver3` the call to `__truncsfbf2` still quiets the 126 NaNs.
The related [vector case](odd.md#a-failure-after-correct-ir) needs two lanes.
Moving or retyping the freeze [does not help](../tests/llvm/bfloat-extend.ll).

`as-if` and `as-if-cuts` used to insert the first pattern. These two
functions therefore became wrong end to end:

```c
#include <stdbool.h>
/* sqrt(x) > 2^-65 is x > 2^-130, word 0x0008. */
bool root(const __bf16 *p) { return __builtin_elementwise_sqrt(*p) > (__bf16)0x1p-65f; }
bool chain(const __bf16 *p) { return *p * (__bf16)2 > (__bf16)0; }
```

Compile to IR with `clang -O2 -march=znver5 -fno-math-errno
-ffp-contract=off -S -emit-llvm`, apply one pass with `opt`, and compile the
result with `clang -O2 -march=znver5`. Wrong answers over all 65,536 words:

| Pipeline | `root` | `chain` |
|---|---:|---:|
| No pass | 0 | 63 |
| `as-if`, before the fix | 119, first `0x0009` | 63 |
| `as-if-cuts`, before the fix | 119 | 127 |
| Either pass, now | 0 | 63 |

The 63 failures without a pass are LLVM's own. It rounds the product back
to BF16 through the same flushing instruction. A declined fold leaves them.

`as-if-divide` had the second pattern on `<1 x bfloat>`. For
`0x0001 / 0x0001 >= 0x3f81` it returned true.

The rule is now in [Lowering.h](../llvm/Lowering.h):

* `as-if`, `as-if-fma` and `as-if-cuts` decline a `bfloat` input unless
  LLVM can prove it is neither undef nor poison. A `noundef` argument or
  load is accepted. This test applies on every target.
* The quotient passes decline `<1 x bfloat>`.
* `as-if-odd`, `as-if-bfone` and `as-if-bfpack` decline a `<1 x bfloat>` FMA
  when an operand would need a freeze, as a plain load does. This repairs
  nothing. Stock LLVM returns a wrong word for `fma(0x3f80, x, 0)` when `x` is
  subnormal, and still does. A one-lane load marked `!noundef` needs no
  freeze, so the passes accept it.

`make llvm-lowering` runs the [regression](../tests/llvm/lowering.py) on
[the comparisons](../tests/llvm/adversarial/bf16_load.ll) and
[the FMA](../tests/llvm/adversarial/bf16_fma_load.ll). It requires unchanged IR
for the loads and a rewrite for defined and two-lane controls. The FMA part
failed for each of the three passes before the rule was added.

No arithmetic or comparison is needed. A load, a `freeze` and a store of `bfloat`
already change 380 words, and on five other targets that copy does not compile.
[A draft report](upstream/llvm-bf16-freeze.md) has the reproducer, the cause and a
suggested fix. `make bf16-freeze` checks it. It has not been sent to LLVM.

## 512-bit vectors that the target splits

`as-if-up-inverse` and `as-if-odd` emit 512-bit intrinsics after checking
for `+avx512f`. That feature does not make a 512-bit type legal. Tuning for
256-bit vectors, or `prefer-vector-width=256` with
`min-legal-vector-width=0`, makes LLVM split such vectors. It cannot split
these intrinsics, so `llc` aborted with “Do not know how to split”.

```c
typedef float v16 __attribute__((vector_size(64)));
void g(const v16 *x, v16 *y) { *y = 1.0f / __builtin_elementwise_sqrt(*x); }

__bf16 b(__bf16 a, __bf16 b, __bf16 c) { return __builtin_elementwise_fma(a, b, c); }
```

| Pass | Function | Aborted for `-march=` | Compiled for |
|---|---|---|---|
| `as-if-up-inverse` | `g` | x86-64-v4, skylake-avx512, cascadelake, cooperlake, sapphirerapids | znver4, znver5 |
| `as-if-odd` | `b` | cooperlake, sapphirerapids | znver4, znver5 |

Stock IR compiled on every target. This was a compile failure, with no
wrong result. The passes now raise `min-legal-vector-width` to 512 on a
function they change, and all these cases compile. `make llvm-lowering`
covers it through [zmm_width.ll](../tests/llvm/adversarial/zmm_width.ll).
The change can also make LLVM use 512-bit registers elsewhere in that
function. Its cost on CPUs that prefer 256-bit vectors is unmeasured.

## Software floating-point target selection

A positive `+avx512f,+fma` feature list can coexist with `+soft-float` or
`"use-soft-float"="true"`. The backend then cannot split a new
target-specific vector operation. [BF16 FMA](../tests/llvm/adversarial/odd_soft.ll)
failed this way with `as-if-odd`, and the [reciprocal](../tests/llvm/adversarial/up_soft.ll)
with `as-if-up-inverse`. Stock IR compiled. After the pass `opt
-verify-each` succeeded and `llc` exited 134.

The [hardware guard](../llvm/HardwareFP.h) now declines software FP and
`noimplicitfloat` functions in these passes and in `as-if-bfone` and
`as-if-bfpack`. `make llvm-lowering` tests each software FP spelling and
their combination. It requires unchanged IR and successful code generation.

## Three failures in native test references

Three C test references were wrong at `660c3734`, with Clang 23.1.5 and
`-fno-fast-math -ffp-contract=off -fno-math-errno`. The passes were not at
fault.

* **3D norm.** The function labeled exact in `tests/llvm/hypot_native.c`
  widened to binary64, summed three squares, took the square root and
  narrowed. For the binary32 words `3f7fffff 397fffff 338f1bbc` the exact
  sum of squares minus `(1−2^-25)²` is `−748767·2^-90`, so the correctly
  rounded norm is `3f7fffff`. Rounding even the exact norm to binary64
  lands on the binary32 midpoint and narrows to `3f800000`. The test now
  links retained calls to the private MPFR symbols above.
* **Exponential.** The long-double reference for `opt_exp_lt_one` in
  `tests/llvm/explog_native.c` gave 1 at `x=−0x1.0000000000001p-54`. The
  optimized comparison was right. For `h=2^-54`, `exp(−h)>1−h`. At the next
  more negative input, `x=−h−2^-106`, the upper bound `1+x+x²/2` is strictly
  below `1−h`. This proves that the cut for `RN64(exp(x))<1` is `x<−h`.
* **Test undefined behavior.** The same driver evaluated
  `INT32_MIN + (−5000)`. The Nix wrappers supply `-fwrapv` for Clang and
  `-fno-strict-overflow` for GCC, which hid it from UBSan. Use `$(UNDEFINED)` of the [Makefile](../Makefile)
  when testing for overflow here. It adds `-fno-wrapv`, and
  `make build/undefined-seen` fails unless a planted overflow stops a
  program of each compiler with a report.

[The target-format driver](../tests/llvm/rounded.h) now computes each
elementary function with GNU MPFR at 24 or 53 significand bits, with the
matching exponent range and [`mpfr_subnormalize`](https://www.mpfr.org/mpfr-current/mpfr.html#Exception-Related-Functions).
The activation tests still use the target CPU for the separate add and
divide, so they check a staged expression. NaN payloads and exception flags
are outside these Boolean tests.

An **untransformed** control passed all 30,928,625 updated comparisons on z.
To repeat it, link `build/explog_native.before.ll` compiled by Clang in place
of `explog_native.opt.o`. The equivalent cube-root control failed at
`403afffffffffffc` for `cbrt(x)<3`. Agreement on a sampled corpus therefore
does not show that a pass did anything.
