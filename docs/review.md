# Independent review of the inherited results

The reference tree is `75a79f767b7779d53a85dfc01bfbd352a951f669`, the
unchanged parent of the initially empty working change in the default jj
workspace. No other jj workspaces were present. The historical claims in
[the register](claim-register.md) refer to this tree. Each finding below
distinguishes observations on that tree from later changes.

Local tests use host z, AMD Ryzen 9 9950X, microcode 0xb404035, x86-64 Linux,
the pinned shell (Clang and LLVM 23.1.5, Lean 4.37.0), default round to
nearest, gradual underflow unless stated. The checkout already had build
products, third-party inputs and ignored logs. An incremental test here
does not demonstrate that a new clone will build or recover those inputs.

## CLM-011. A name does not establish function semantics

**Refuted** for arbitrary ordinary LLVM IR. The [minimal module](../tests/llvm/adversarial/shadow.ll)
defines an internal pure, terminating, nonthrowing function named `sechf`
returning 2. Its comparison with 1 is true. On the baseline, run the
following with the fixture copied into place.

```sh
make -B plugin
for pipeline in 'default<O3>' 'function(as-if-century),default<O3>'; do
    opt -load-pass-plugin=build/AsIf.so -passes="$pipeline" -verify-each \
        -S tests/llvm/adversarial/shadow.ll -o - | grep 'ret i32'
done
```

The first pipeline returns 1 and the second returns 0. A separate rebuild
with the flags from llvm/targets.mk matched the inherited plugin SHA-256
`dffad4fbe233a9667bf1571550d25788609a1107ec4ec846c330a1d621bf24f4`.
`CenturyPass::classify` accepts the name and memory attribute, then uses
the range of mathematical sech. No rounding, NaN or interposition is
needed. The IR verifier accepts both results. This is a failure of the
rewrite precondition, independent of the numerical quality of the kernel.

## CLM-015. The reduction starts at tile summaries

**Refuted** as a sufficient condition on the C leaf computation. The
[gap-one witness and two scaling defects](attention-boundary.md)
distinguish the Lean result from the claimed implementation bridge.

## CLM-025. The inherited tests were insufficient

**Refuted** for the full-domain claim. The original incremental
`direnv exec . make check` on z exited successfully, including the native
LLVM sweeps. These check selected predicates relative to implementations.
They did not detect the [incorrect numerical words](math-audit.md) or
the [name collision](#clm-011-a-name-does-not-establish-function-semantics).
[Corrected tail results](math-tails.md) cover the seven listed ranges.

The [compiler audit](compiler-audit.md) also reproduces loss of
nontermination and a comparison that changes with a real libm binding.

## CLM-024. Finite operands and vector length

**Overstated** for physical lanes. [Dot2 and vector length probes](cross-audit.md)
distinguish agreement on normal inputs, overflow, NaN propagation and
implementation-specific choices of active lanes. The observed discrepancies
are consistent with the narrower statements about the Lean models.

A [second full-domain failure](exp2-rounding.md) shows how a shared
binary64 reference hid errors in exp2. It changes a causal attention
result even with perfectly reproducible arithmetic across the CPUs.
