# as-if

**How much of a computation can we discard while preserving exactly what
the caller observes?**

as-if is a research lab for floating-point arithmetic, compilers and machine
learning systems. We start with a reference execution and specify which
differences matter to its caller. Then we look for the least information
that determines the answer. A proof can show that a shortcut works.
A pair of indistinguishable inputs can show why a cheaper shortcut fails.

[Method](docs/methodology.md) · [Studies](docs/README.md) · [Worked reviews](docs/research.md) · [Claim register](docs/claim-register.md) · [Run guide](docs/running.md)

## One question across the lab

| What the caller observes | What might be unnecessary | Where to start |
| --- | --- | --- |
| The intermediate words from range reduction | Reading the whole table | [Which probes certify a replacement?](docs/reduction-windows.md) |
| Which source edits pass a set of checks | Testing every possible input | [Which tests distinguish all the edits?](docs/guard-tests.md) |
| A correctly rounded distance | Saving the inputs after computing a wider sum and root | [Which bit does widening lose?](docs/norm-cells.md) |
| A single-rounded BF16 result | Retaining an entire addend | [What must survive a fused multiply-add?](docs/bfone-message.md) |
| The exact word returned by a CPU call | Saving the input while a GPU runs | [How much of a NaN must survive?](docs/nan-messages.md) |
| The BF16 words left in memory | Reading the source again after conversion | [Which lanes must be read twice?](docs/bf16-masked.md) |
| A decision about a serial sum | Replaying the additions in order | [When can parallel work settle a threshold?](docs/observed-mean.md) |
| The result of two loop iterations | Keeping a choice fixed across uses | [When can a compiler split one choice?](docs/choice-sharing.md) |
| The first maximum of rounded probabilities | Computing a whole softmax | [Can normalization change the winner?](docs/softmax-index.md) |
| The pixels left by an overlapping image filter | Preserving the original buffering schedule | [Which changes can a test detect?](docs/line-visibility.md) |
| The winning vocabulary index | Computing every score | [Which rows must an exact decoder read?](docs/index-search.md) |

The [Lean definitions](AsIf/Semantics/Observation.lean) express what it
means for partial information to force an answer. The [worked proofs](AsIf/Observations.lean),
[Mathlib studies](real/AsIfReal.lean) and [independent checks](tests/observations) show how that question changes
when the scarce resource is storage, comparisons, shared choices or exact
queries.

The name comes from the *as-if rule*. A program may change how it computes
a result while preserving its observable behavior. Which behavior counts
depends on the contract. It can include the order of ties, the sign of zero,
the generator state after a call or the memory a function leaves behind.

## Evaluate a finding

Choose a claim in the [register](docs/claim-register.md) and
[inspect its evidence](VERIFICATION.md#reviewing-a-finding). The
[coverage index](docs/claim-coverage.md) gives the object proved, the
domain tested and the timing evidence for each claim. Try to break the
argument with a [counterexample](docs/review.md). Several exposed
errors in the checkers themselves.

To follow a result into a real system, trace a [linked executable](docs/machine-code.md),
inspect a [compiler rewrite](docs/ordered-llvm.md) or examine a
[library optimization](docs/ndimage-linked.md). The
[verification guide](VERIFICATION.md) separates proofs about a model
from evidence about the path a benchmark executed. The
[optimization portfolio](docs/optimization-portfolio.md) compares candidates
against the code they would replace.

## Get started

Install [Nix](https://nixos.org/download/) with flakes enabled. The focused
checks below use the pinned toolchain and need no model weights or GPU.

```sh
git clone https://github.com/phongndo/as-if
cd as-if
nix develop --command make doctor observations
```

The [run guide](docs/running.md) covers the full proof build, kernel replay,
native tests and offline review of archived experiments.

| Directory | Contents |
| --- | --- |
| [`AsIf/`](AsIf) | Lean models of arithmetic and instructions, algorithms and machine-code proofs |
| [`real/`](real) | Proofs relating computations to real functions, using Mathlib |
| [`kernels/`](kernels) | C, assembly and accelerator kernels |
| [`llvm/`](llvm) | Experimental compiler passes |
| [`tests/`](tests) | Differential tests, exhaustive sweeps, proof audits and planted defects |
| [`benchmarks/`](benchmarks) | Measurement protocol, harnesses, readers and archived data |
| [`tools/`](tools) | Evidence review, build and CI tooling |
| [`docs/`](docs/README.md) | Studies, limitations and prior work |

The goal is to contribute durable improvements to existing compilers,
libraries and runtimes, and reusable proofs to other researchers.
Interfaces here are experimental. No proof covers a whole application or
model. Most CPU measurements come from one machine.

[Contributing](CONTRIBUTING.md) · [Roadmap](ROADMAP.md) · [Citation](CITATION.cff) · [Licensing](LICENSING.md) · [Security](SECURITY.md) · [Governance](GOVERNANCE.md)

[Verified Garbage](https://verified-garbage.dev/) inspired this project's
approach to combining automated optimization with formal verification.
