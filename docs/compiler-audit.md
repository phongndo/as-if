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
