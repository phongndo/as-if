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

Submit original software under [Apache-2.0 WITH LLVM-exception](LICENSE). For
documentation and files with separate notices, follow the [licensing guide](LICENSING.md).
Flag third-party materials before review. Only offer an MIT alternative for a
llama.cpp patch if all relevant rightsholders agree and the files explicitly
say so. Contributors retain their rights.

Upstream projects have separate rules. Check their current licensing and AI disclosure policies before preparing a patch. Ask all relevant rightsholders before offering different terms.
