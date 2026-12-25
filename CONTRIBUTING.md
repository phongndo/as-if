# Contributing to as-if

A failing input with its expected and observed bits is useful even without a
fix. For a change, start with one small, reproducible step.

1. **Contract.** State the input bits, exceptional values, rounding, aliasing,
   bounds, scheduling and observable output that matter.
2. **Evidence.** Name the theorem and its assumptions. Link the byte check for
   a machine-code claim. Keep both separate from tests on hardware.
3. **Checks.** Run the checks in [AGENTS.md](AGENTS.md#check-a-change). Report
   skips, timeouts and failures. A new check must fail on a wrong
   implementation.
4. **Speed.** Follow the [benchmark protocol](benchmarks/README.md): the
   strongest available baseline, the same numerical contract, absolute times,
   raw data, and regressions beside gains.
5. **Origin.** Say where code, constants, data and generated files came from,
   and preserve notices. Leave private traces, credentials and model files out.

## Review and AI assistance

Follow the [review procedure](VERIFICATION.md#reviewing-a-finding).
Include the claim ID, strongest counterexample tried, evidence that the
control reached the check, and remaining gaps. Update the
[coverage index](docs/claim-coverage.md) and run `make claim-review`.

Disclose the tools you used, what they produced and what you checked yourself.
Be ready to explain and debug the change without them. A reviewer should ask
whether the statement describes the intended computation, including the
instruction model and every bridge to the running program. A valid proof can
still describe the wrong operation.

## Continuous integration

Each job starts from a clean checkout. The `check` job requires all of them.

| Job | Command | What it covers |
| --- | --- | --- |
| Unit | `python3 -BOu tools/ci.py unit` | The benchmark and CI tools, with corrupted inputs, and links in the documentation |
| Proofs | `bash tools/ci.sh proofs` | Lean build, axiom audit, fresh replay and byte checks. It adds `make check` when the runner has every required CPU feature and warns otherwise |
| Kernels | `bash tools/ci.sh kernels` | Portable kernels, LLVM passes, cross-target code generation and software Vulkan |
| Evidence | `bash tools/ci.sh evidence` | Archived measurements: hashes, schemas and recomputed statistics |
| Sweeps | `bash tools/ci.sh sweeps --shard I/6` | Every binary32 input through each math-library fold |
| Cross | `python3 -B tests/cross/leaves.py` in the `cross` shell | RISC-V and AArch64 assembly under QEMU |

CI does not time anything and has no physical GPU, RISC-V board or model
weights. For a hardware claim, attach results from that device at the reviewed
revision. The [verification guide](VERIFICATION.md) and
[tier notes](docs/verification-tiers.md) describe the limits.

## Rights and credit

By submitting original software, you agree to license it under both the
[Apache License 2.0 with LLVM exceptions](LICENSE-APACHE) and the
[MIT License](LICENSE-MIT). Recipients can choose either license.
Contributors retain their rights.

For documentation and files with separate notices, follow the
[licensing guide](LICENSING.md). Flag third-party material before review and
preserve its original terms.

Upstream projects have their own rules. Check their licensing and AI
disclosure policies before preparing a patch. Ask all relevant rightsholders
before offering different terms.
