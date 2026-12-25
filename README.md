# as-if

**How much faster can a program run and still give exactly the same answer?**

as-if studies which floating-point optimizations preserve the bits a caller
can observe. We use Lean proofs, exhaustive tests and checks of compiled
instructions to study correctness. We measure performance separately against
the code an optimization would replace.

The name comes from the *as-if rule*. A program can change how it computes a
result as long as it preserves the behavior that matters to the caller.

## Three places to start

- [When can a compiler skip a square root?](docs/root.md) Rounding can
  change a comparison that looks obvious on paper.
- [Why does batching change a model's next token?](docs/matrix.md) The order
  of additions changes the last bits, and sometimes the decision.
- [How do you check the code that actually runs?](docs/x86.md) Follow one
  conversion from its specification to the bytes in an executable.

## How to evaluate a finding

The [coverage index](docs/claim-coverage.md) shows which results rest on
mathematical proofs, checks of executable bytes, hardware runs or timings.
It also gives a way to challenge each finding.

The [research guide](docs/README.md) indexes the studies by question.
For a worked example, start with [rounding a fused multiply-add to
BF16](docs/bfone.md).

1. Compare the proposed correction with [prior work](docs/claim-register.md#prior-art).
2. Look up CLM-008a through CLM-008d in the [claim register](docs/claim-register.md#narrow-formats)
   for the assumptions and commands to check the claims.
3. Read the [timing study](docs/bfone-results.md) to compare the generated code
   with the fastest handwritten implementation tested.

For proofs about compiled functions, the [machine-code guide](docs/machine-code.md)
explains how the proof starts from executable bytes and which parts of the
instruction model a reviewer still has to trust.

## What is here

| Directory | Contents |
| --- | --- |
| [`AsIf/`](AsIf) | Lean 4 definitions of floating-point formats and instructions, with proofs about algorithms and machine code |
| [`kernels/`](kernels) | C, assembly and GPU kernels |
| [`llvm/`](llvm) | LLVM passes that apply the proved rewrites |
| [`benchmarks/`](benchmarks) | Timing harnesses, the measurement protocol and archived raw data |
| [`tests/`](tests) | Exhaustive, differential and corruption tests |
| [`docs/`](docs/README.md) | One page per study, with assumptions, results and counterexamples |

## Status

This is a research and verification lab, not a supported end-user library or
out-of-tree compiler plugin. Proven, high-impact findings are meant to be
upstreamed into tools people already use—such as LLVM, GCC, `llama.cpp`/`ggml`,
or standard math libraries—or shared as reusable Lean proofs. Its interfaces
can change, and most CPU timings come from one machine. No proof covers a whole
program or model. The [claim register](docs/claim-register.md) lists what is
proved, tested, measured, corrected or withdrawn, with links to the evidence.
The [verification guide](VERIFICATION.md) explains what each kind of check
can and cannot show.

## Get started

You need [Nix](https://nixos.org/download/) with flakes enabled.

```sh
git clone https://github.com/phongndo/as-if && cd as-if
nix develop --command make doctor proof
```

The [run guide](docs/running.md) covers the other checks and their hardware
needs. To take part, read [how to contribute](CONTRIBUTING.md) and
[how we benchmark](benchmarks/README.md).

[Cite this work](CITATION.cff) · [Licensing](LICENSING.md) · [Security](SECURITY.md) · [Governance](GOVERNANCE.md)

[Verified Garbage](https://verified-garbage.dev/) inspired this project's
approach to combining automated optimization with formal verification.
