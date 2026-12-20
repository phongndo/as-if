# Research roadmap

The goal is to discover faster numerical algorithms, verify their behavior
and make them easy to use. These are open research problems and proposed
deliverables.

- **Independent replication.** Rebuild the [BF16 example](VERIFICATION.md)
  on a second machine. Check the theorem assumptions, executable bytes and
  hardware results. Report disagreements with the smallest failing input.
- **Reusable kernels.** Package a first conversion routine for Lean, C and
  C++. Test tails, overlap, CPU dispatch and exceptional values.
- **Algorithm discovery.** Fix a baseline and accuracy contract before
  searching. Keep counterexamples and search costs alongside the winning
  candidate, its proof and paired timings.
- **Reproducible inference.** Match quantization and context settings,
  expand prompt and hardware coverage, and document regressions.
- **Research artifacts.** Publish a paper with reproducible experiments
  and prepare focused contributions to LLVM and llama.cpp.

See [Contributing](CONTRIBUTING.md) for how to submit a reproduction or patch.
