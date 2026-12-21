# What a passing check establishes

## Reproduced false positives

These paths at `f58634cd` matched the inherited `75a79f76` files.
The experiments below exercise the readers on local copies or in memory.
They show that bad evidence could be accepted. They do not show that the
archived measurements were fabricated.

* `python3 tools/discover.py --task gelu_gate --verify-lean
  AsIf.AbsentCIProbe` reported a failed build but exited zero.
  A successful replay of any supplied module also stamped all numerical
  candidates with the same success string. It did not check a theorem
  connecting that module to a candidate. The driver never ran the
  advertised axiom audit. The GELU and SiLU cases printed two error
  counts and kept only GELU. Replacing the SiLU count with a nonzero
  value still gave a zero-error report. The smoke test depended on
  Python `assert`, which disappears under `python3 -O`.
* In each of the four retained pass-cost studies, replace every timing
  line with `-100000.0000 (987.0%)` followed by its original pass label.
  `benchmarks/passes.py` reported positive 100,000-second medians.
  The match ignored the sign, number of fields and percentage range.
  The two generic replay commands also accepted a different study
  or missing fixture and tool identities.
* After `make bfone-row-proof bfone-proof bfpack-proof`, import
  `CheckBFOne`, `CheckBFOneRow`, `CheckBFPack` and `CheckBFPackRow`
  with `LEAN_PATH=build`. For each name, get the module index from the
  environment and inspect `env.header.moduleData[idx.toNat]!.constants`.
  The four arrays were empty despite 5, 2, 6 and 4 source examples.
  The examples were checked during elaboration. No generated lane
  declaration survived for the subsequent fresh replay.
* `tools/ci.sh proofs` skipped the entire extended `check` prerequisite
  list when any requested CPU feature was absent. This lost architecture-
  independent checks, including compiler proofs and the independent
  oracle regression corpus. Meanwhile `kernels` invoked `test-discover`
  unconditionally, which built C with `-mavx512f -mfma` even though the
  programs used scalar C.

The same distinction matters for live experiments. Replaying stored
observations can test identities, completeness and arithmetic. It cannot
establish that a named device executed the program or that the current
source still produces the archived outputs.
