# Contributing to as-if

Start with one small, reproducible change. A failing input with its expected and observed bits is useful even without a fix.

1. Describe the contract. Specify input bits, exceptional values, rounding, aliasing, bounds, scheduling and observable output wherever relevant.
2. Identify the evidence. Name the Lean theorem and assumptions, link the byte check for any machine-code claim, and distinguish both from tests on hardware.
3. Run `make doctor` and `make check` in the pinned shell. For proof changes run `make replay`. Import new proofs through AsIf.lean and extend tests/Audit.lean for new root namespaces. Report any skips or failures.
4. Follow benchmarks/README.md for speed claims. Compare equivalent workloads and numerical contracts on a quiet host. Record revisions, exact flags, input hashes, raw measurements, uncertainty and regressions.
5. State where the code, constants, data and generated artifacts came from. Preserve notices. Keep private traces, credentials and model files out of patches.

## Human review and AI assistance

Disclose tools used, what they produced and what you checked yourself. Be ready to explain the implementation and debug it independently. A reviewer should check that the statement matches the intended computation, including the instruction model and any bridge to the running program. A passing proof can still describe the wrong operation.

## Rights and credit

By submitting original software, you agree to license it under both the
[Apache License 2.0 with LLVM exceptions](LICENSE-APACHE) and the
[MIT License](LICENSE-MIT). Recipients can choose either license.
Contributors retain their rights.

For documentation and files with separate notices, follow the
[licensing guide](LICENSING.md). Flag third-party material before review
and preserve its original terms.

Upstream projects have separate rules. Check their current licensing and AI disclosure policies before preparing a patch. Ask all relevant rightsholders before offering different terms.

## Continuous integration

Pull requests and pushes to main run four jobs in parallel. To reproduce
them, use a clean checkout in the pinned shell for each command.

| Command | Coverage |
| --- | --- |
| `make bench-test` | Fast regression tests for the benchmark tools |
| `bash tools/ci.sh proofs` | Lean build, axiom audit, fresh replay, machine-code and shader checks, plus the full `make check` on supported CPUs |
| `bash tools/ci.sh kernels` | LLVM transformations, cross-target code generation, discovery tests, exhaustive scalar BF16 and image checks, software Vulkan |
| `bash tools/ci.sh evidence` | Recheck the archived experiments and recorded GPU evidence |

The aggregate `check` requires every job to succeed. Review the run summary
for missing CPU features. For hardware claims, attach results from the target
device at the reviewed revision, following [VERIFICATION.md](VERIFICATION.md).
For speed claims, follow the [benchmark protocol](benchmarks/README.md).
CI checks the archived measurements without retiming the workloads.
