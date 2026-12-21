# Testing the preconditions of LLVM comparison rewrites

[Review](review.md) · [Historical claims](claim-register.md#clm-011--monotone-preimage-framework--45-registered-llvm-23-passes-as-if-)

## Failures at 75a79f76

CLM-011 is **refuted** for the ordinary IR accepted by the inherited
plugin. The [name collision](review.md#clm-011-a-name-does-not-establish-function-semantics)
is independent of numerical accuracy. There are two further failures.

* [Progress](../tests/llvm/adversarial/progress.ll). Run the same
  `as-if-century` test as for the collision. The callee uses no memory
  and never returns. The original optimized IR branches back to
  `forever.i`. With the pass, main returns 0. Neither `mustprogress`
  nor `willreturn` is present. Inspection suffices, no hanging run is
  needed. This exposes an effect of deleting a call.
* [Library binding](../tests/llvm/adversarial/libm.ll). The library
  function is real, the declaration has `nounwind willreturn memory(none)`,
  and no exception or errno observation is needed. With glibc 2.44
  (Nix glibc-2.44-57) on z, expf(0x3f8f54eb) returns 0x40441b7a.
  [Arb](math-audit.md) bounds the real value between
  3.06417691699654380876936027 and 3.06417691699654380876936028,
  which rounds to 0x40441b79. Checking equality with the library word
  returns 1 for both the regular call and the lowered llvm.exp.f32.
  The pass replaces both functions by 0. This mismatch depends on
  libm and lowering. LLVM describes [exp](https://llvm.org/docs/LangRef.html#llvm-exp-intrinsic)
  by reference to the corresponding libm, without traps or errno.
  Mathematical correct rounding is an additional assumption.

Reproduce the latter with the fixture and [driver](../tests/llvm/adversarial/libm.c)
copied to the original tree, on the same host, using LLVM 23.1.5.

```sh
make -B plugin
for pipeline in 'default<O3>' 'function(as-if-explog),default<O3>'; do
  opt -load-pass-plugin=build/AsIf.so -passes="$pipeline" -verify-each -S \
    tests/llvm/adversarial/libm.ll -o build/libm.ll
  clang -Wno-override-module -O2 -fno-builtin -fno-lto \
    tests/llvm/adversarial/libm.c build/libm.ll -lm -o build/libm
  ./build/libm
done
```

Both pipelines pass the IR verifier. The second driver exits nonzero
on this glibc. `./build/oracle expf 3f8f54eb` on the audited revision
prints the interval and expected word.

## Generated refusal matrix

`python3 -B tests/llvm/adversarial/contracts.py --historical` runs
[one positive and several perturbed fixtures](../tests/llvm/adversarial/contracts.py)
for each of the 35 pipelines recognizing calls by name. Each pipeline
runs separately, without an optimization pipeline erasing the evidence.
With the inherited binary, all 35 positives changed. The number of pass
families that changed the original predicate under each perturbation
was as follows.

| Perturbation | Families |
|---|---:|
| Missing numerical contract, or unknown version | 35 each |
| Convergent | 35 |
| No nounwind, or no willreturn | 31 each |
| nobuiltin, strict caller, strict call, fpmath metadata, deopt bundle, or non-IEEE denormals | 25 each |
| Shared result | 19 |
| Read-only memory, or contract flag on the comparison | 6 each |
| Unrestricted memory, or contract flag on the call | 0 each |

These are **policy differences** relative to the conservative controls
in this test. An altered comparison can leave the call in place. Some
attributes allow refinement. The table alone does not demonstrate a
miscompilation, and one named function per family cannot test every
member, threshold, composition or control flow.

## Changes on a refused threshold

At the inherited revision, running the following on the
[double-precision fixture](../tests/llvm/adversarial/hypot-noop.ll)
inserts two dead freezes before rejecting the comparison against −1.

```sh
opt -load-pass-plugin=build/AsIf.so -passes=as-if-hypot -verify-each \
  -S tests/llvm/adversarial/hypot-noop.ll -o -
```

The pass reports no change and preserves all analyses. This is a pass
bookkeeping defect. The two dead instructions leave the returned value
unchanged.

## Opt-in boundary for numerical calls

[The shared check](../llvm/MathContract.h) now rejects unmarked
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
otherwise be duplicated. An unconstrained `x*x` no longer suffices
to establish nonnegativity for lgamma. The double hypot path waits
until a constant threshold is accepted before inserting freezes.

For controlled fixtures and historical experiments the explicit flag
`-as-if-assume-math-contract` supplies the same assertion module-wide
for unmarked calls. An explicit unknown version still fails closed.
The make variable `MATH_OPT` selects this mode. This is an experimental
assumption, **unjustified for general system libm**. The speed of an
opted-in transformation alone cannot establish a speedup at equal
semantics. Avoid this flag for ordinary code.

On z, `make math-contracts` preserves all three original counterexamples.
With and without the default O3 pipeline the unmarked expf comparisons
remain. The linked program reports 1 for both versions. The negative
hypot threshold leaves no freeze. The generated tests also check
declaration tags, explicit overrides, runtime thresholds, undefined
inputs, poison, an existing freeze and cross-block uses. Each pipeline
must still remove its positive call. These checks cover admission and
IR structure. Numerical cut correctness is a separate question.

## NaN thresholds and unconditional truth

Four more **refutations** at `75a79f76` are independent of the
callee and approximation error. Copy [nan.ll](../tests/llvm/adversarial/nan.ll)
to the original tree and run with the original plugin.

```sh
for pipeline in 'default<O3>' 'function(as-if-trigamma,as-if-bessel-i,as-if-bessel-k,as-if-logit,as-if-century),default<O3>'; do
  opt -load-pass-plugin=build/AsIf.so -passes="$pipeline" -verify-each \
      -S tests/llvm/adversarial/nan.ll -o - | grep 'ret i1'
done
```

The control gives false, true, true, true, true. The inherited
pipeline gives true, false, false, false, true.

* An ordered greater-than comparison with a NaN threshold must be
  false. The trigamma pipeline guards the trigamma branch against NaN
  but passes NaN into a monotone range search for log Φ, exprel and
  log erfc. Both less-than and less-or-equal are false, which the
  search interprets as greater-than.
* Bessel I, Bessel K and logit use LLVM's `isUnordered` to fold a NaN
  threshold. This excludes `fcmp true`. The result of that predicate
  is true even with a NaN operand.
* Inspecting `-passes=as-if-century` before O3 shows an extra unused
  fabs for the last case. Its comparator constructs a magnitude and
  then declines to translate `fcmp true`.

The opt-in checks at `e3ca7ea7` do not fix these failures on explicitly
tagged calls. The [native probe](../tests/llvm/adversarial/predicates.py)
with that plugin and reference at `5b6588f7` found 36,890 failing
16-bit masks out of 5,501,876 for the initial grid on z at O3. Each
mask contains one bit per LLVM floating-point predicate, including
both unconditional values. The failures are concentrated in the above
NaN cases. Repeated input words at the same threshold do not constitute
independent discoveries.

### Corrected comparison folding

After [the call gate](../llvm/MathContract.h), the affected matchers
handle unconditional predicates and NaN thresholds before building IR
or searching ordered ranges. On the reduced module, each return is
now the expected constant both directly and after O3. The fixtures
are part of `make math-contracts`.

On z, rebuilding the plugin with the flags in
[targets.mk](../llvm/targets.mk) and rerunning the same grid with
the corrected code gave **zero mismatches in 5,501,876 masks** at
both O0 and O3. The [generator](../tests/llvm/adversarial/predicates.py)
produces separate modules for 34 pipelines, each with one independent
single-use call per predicate and alternating operand orders. It runs
the pass before generic optimization, links the modules, runs the
requested default optimization pipeline and lowers with llc. The
input and reference pairs have SHA-256
`a5a3b75b7db1b62aff3f0c8eaa634abfc35e84f2bf8526e38db619b309eb97c0`.
There are 239,212 such pairs across the tested expressions. The input
grid includes every binary exponent, reflected words, neighbors of
representative constants and words mined from the emitted IR. Extraction
of integer encodings is heuristic. There are 23 threshold words per
expression including both zeros, infinities and a quiet NaN.

30,388 of 31,280 original call sites disappeared at the plugin step.
For untranslated calls the probe links the corresponding C candidate
under a private test name. A mask can include both types. The
[driver](../tests/llvm/adversarial/predicates.c) compares to the
[Arb reference](math-audit.md) or to the specific composite arithmetic
graph. For composite sigmoid, the exp result comes from Arb and the
remaining add and divide run in binary32. For reciprocal of sqrt the
reference is host `1.0f / sqrtf(x)`, which also tests zero signs but
can share a hardware lowering with untranslated code. The lgamma
expression is lgamma(abs(x)). These experiments sample binary32
comparisons. They neither test all thresholds nor validate binary64,
other library implementations, or the separate hypot pipeline.

### Two- and three-dimensional norms

The remaining named-call pipeline uses an independent
[integer square-root oracle](../tests/oracle/norms.py) for the
comparison and [MPFR](../tests/oracle/hypot_ref.c) to implement
surviving library calls. After the plugin step the test renames
retained calls to private reference symbols, then runs the default
pipeline. The library computes the exact sum of up to three binary64
squares at 4,224 bits, checking exactness of each arithmetic step.
Directed square roots must round to a common endpoint word. Both
references follow the project rule for infinity and signaling NaNs.

[The probes](../tests/oracle/hypot_ir.py) include eight ordered and
unordered inequalities with both operand orders, binary32 and
binary64, two-dimensional runtime thresholds, three-dimensional
constant thresholds, branch-only uses, and the ends of the guarded
exponent bands. The generator checks that the expected conditional
slow paths are present before lowering. On z the generated stream of
400,700 eight-bit masks (SHA-256 of records
`25bb310693fdbd86d09b698c4d454ce951268525e7ad772b4e44423723c39791`)
matched at O0 and O3. This is a sampled comparison test under an
explicit binding. It cannot validate the accuracy of libm or C++
standard library overloads.

## One call, two loop observations

**Refuted for the first repair** at `68bde2d5`. The [two-iteration
fixture](../tests/llvm/adversarial/loop-freeze.ll) passes an unstable
selection of 0 or 2 to a single call returning a defined value. No
`noundef` constraint applies to the argument. Both comparisons must
observe the same result, so their XOR must be false. The pass inserts
a freeze inside the loop, after deleting the call in the preheader.
The [LLVM freeze rule](https://llvm.org/docs/LangRef.html#freeze-instruction)
permits independent choices for the two resulting freezes after unrolling.
Since sech(0) is above 0.5 and sech(2) is below it, true has become a
possible result. No subnormal, rounding boundary or library discrepancy
is involved.

To see this, build the plugin at that revision and use the fixture
from this checkout.

```sh
opt -load-pass-plugin=build/AsIf.so -verify-each -S \
    -passes='as-if-century,loop-unroll<full-unroll-max=2>' \
    tests/llvm/adversarial/loop-freeze.ll -o -
```

At LLVM 23.1.5 the source reduces to false under `default<O3>`.
The unrolled transformed IR contains both `%asif.input` and
`%asif.input.1`. O3 may still choose the same value for both.
This is an IR refinement counterexample. It does not establish that
a particular backend emits a program returning true. The generated
test at that plugin revision also rewrites the related loop fixture
for all 35 named math pipelines. That detects a missing precaution
and does not independently establish a wrong answer for each function.

The revised gate declines a named math rewrite when an operand can
be unstable and the matched single-use chain up to the comparison
crosses a basic-block boundary or a phi. For operands LLVM proves
defined, the cross-block case remains eligible. The guard for host
rounding and SSE flush modes also applies to the intrinsic sqrt search.
On z `make math-contracts` rejects the unstable loop for all named
pipelines and preserves the positive defined diamond cases. The
dedicated fixture retains its one call through unrolling. These
are regression checks on the named mathematical matches. They do
not settle all compound operations or the unrelated arithmetic passes.

## Software floating-point target selection

Two pointer-based loops compile with LLVM 23.1.5 on z but fail after
lowering. A positive `+avx512f,+fma` feature list can coexist with
`+soft-float` or `"use-soft-float"="true"`. The backend then has no
legal way to split the new target-specific vector operation.

* [BF16 FMA](../tests/llvm/adversarial/odd_soft.ll) fails with
  `as-if-odd`. The archived original plugin (SHA-256
  `dffad4fbe233a9667bf1571550d25788609a1107ec4ec846c330a1d621bf24f4`)
  and the plugin at `71ce5034` emitted identical failing IR.
  `Odd.h` is unchanged from `75a79f76` at that point. Both
  `as-if-bfone` and `as-if-bfpack` compiled the same input.
* [Reciprocal](../tests/llvm/adversarial/up_soft.ll) fails with
  `as-if-up-inverse` at `71ce5034`, including when either of the two
  software FP options is supplied alone. This pass was added during
  the review.

Use the fixtures from this checkout with the indicated historical
plugin. The first `llc` exits 0 for both examples. After the pass
`opt -verify-each` succeeds and `llc` exits 134 with “Do not know
how to split the result of this operator!” on this host.

```sh
for item in 'odd odd_soft' 'up-inverse up_soft'; do
  read -r pass fixture <<<"$item"
  ir=tests/llvm/adversarial/$fixture.ll
  llc -filetype=null "$ir"
  opt -load-pass-plugin=build/AsIf.so -passes="as-if-$pass" -verify-each \
      "$ir" -o "build/$fixture.bc"
  llc -filetype=null "build/$fixture.bc"
done
```

The [common hardware guard](../llvm/HardwareFP.h) declines software
FP in the four affected or related passes. It also declines functions
marked noimplicitfloat. [The regression](../tests/llvm/soft_fp.py)
tests each software FP spelling and their combination. It requires
unchanged IR and successful code generation. Run `make soft-fp`.

## Three failures in native test references

Reproduced on z before changing the fixtures, `660c3734`, Clang 23.1.5,
`-fno-fast-math -ffp-contract=off -fno-math-errno`. The C test files
inherit these issues from `75a79f76`. They are separable from the
[integer and MPFR comparison above](#two--and-three-dimensional-norms).

* The 3D C function labeled exact in `tests/llvm/hypot_native.c`
  widens to binary64, sums three squares, takes square root and
  narrows. Take binary32 words `3f7fffff 397fffff 338f1bbc`. The
  exact sum of squares minus `(1−2^-25)²` is `−748767·2^-90`.
  Thus the correctly rounded norm is `3f7fffff`. Even the **exact**
  norm evaluated to nearest binary64 lands on the binary32 midpoint.
  The narrowed answer is `3f800000`. With these inputs and `n=1`,
  `hypot3_loop_f32_lt_1` returned false and the exact comparison
  `as_if_hypotf3_lt_exact` returned true. The guarded transformation
  can call the supplied function near the cut. This failure violates
  the test's claimed binding to a correctly rounded function.
  It does not by itself falsify the guarded transform under that
  binding. The binary64 test also accepted either answer when host
  `hypot` and the project's corrected norm disagreed.
* The long-double reference for `opt_exp_lt_one` in
  `tests/llvm/explog_native.c` gives `1.0` after narrowing `expl(x)`
  at `x=−0x1.0000000000001p-54` (64 significand bits on z).
  The optimized comparison correctly gives true. For `h=2^-54`,
  `exp(−h)>1−h`. At the next more negative binary64 input,
  `x=−h−2^-106`, the upper bound `1+x+x²/2` is strictly below
  `1−h`. This proves the cut for `RN64(exp(x))<1` is `x<−h`.
  The old grid centered on zero missed it. Its broad binary32 sweep
  is strided by 2,048 and never constituted exhaustive verification.
* At `centers32[k]=−0.0f` the same driver evaluated signed
  `INT32_MIN + (−5000)`. After `make explog-native`, build the driver
  with `clang -std=c11 -O1 -march=x86-64 -fsanitize=undefined
  -fno-sanitize-recover=all -fno-wrapv tests/llvm/explog_native.c
  build/explog_native.opt.o -lm -o build/explog-ub`. Running this
  binary reports the overflow. Omitting `-fno-wrapv` hid the issue
  in this shell because the Clang wrapper supplies `-fwrapv`.
  Separately, `clang -std=c11 -march=x86-64 -fsyntax-only
  tests/llvm/hypot_native.c` fails because both scalar norm
  functions were inside `#ifdef __AVX512F__` in the header.

### Corrected elementary references and a no-op control

[The target-format driver](../tests/llvm/rounded.h) computes each
elementary function with GNU MPFR at 24 or 53 significand bits,
with the matching exponent range and the original ternary result
passed to [`mpfr_subnormalize`](https://www.mpfr.org/mpfr-current/mpfr.html#Exception-Related-Functions).
The activation tests still use the target CPU for the separate add
and divide. This checks a staged expression. It does not round the
real-valued composite in one operation. Boundary controls include
underflow ties in both formats, saturation and the analytic cut above.
NaN payloads and exception flags are outside these Boolean tests.

As a negative control, compile `build/explog_native.before.ll` directly
with `clang -march=x86-64 -O3 -fno-math-errno -ffp-contract=off -c`
and link the resulting object in place of `explog_native.opt.o`.
On z even this **untransformed** control passed all 30,928,625
updated comparisons. The equivalent cube-root control failed at
`403afffffffffffc` for `cbrt(x)<3`. Agreement on a sampled corpus
cannot demonstrate that an optimizer eliminated the calls.

### Repairing the norm binding

The native test now links retained binary64 and 3D norm calls to
[private MPFR symbols](../tests/oracle/hypot_ref.c). Its binary64
test requires agreement with the corrected scalar word, with no
exception for a conflicting host answer. The 3D counterexample must
pass separately through MPFR, the integer predicate and the compiled
loop. Moving the vector guard below the scalar code permits this check
on baseline x86-64.

The expanded `hypot-preimages` grid includes all six permutations
of the triple. The generated stream of 407,970 comparison masks
(SHA-256 `842c90b85cb629affe238c52324916e3a6b01e98fc5b7ddf8351c5f63d12d6e4`)
passed at O0 and O3. Both builds rejected missing, truncated,
overlong and bit-corrupted streams. The C and generated IR tests
share the private fallback. The integer square-root oracle remains
independent of it. A plain `hypot3f` symbol alone promises none of
these rounding semantics.
