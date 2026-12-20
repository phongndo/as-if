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
