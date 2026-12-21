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

## Screening, proof and timing

The [discovery driver](../tools/discover.py) builds scalar C using
explicit `fmaf`, skips the old unpaired stopwatch and reports
the three root candidates independently. Its ordinary root screen
tests 65,536 evenly spaced significands in each of two binades plus
12 boundary inputs. `--exhaustive-mantissa` visits every significand
in those binades. Neither command covers all input words. The
polynomial screen uses 4,097 points per polynomial, with references
rounded from host double calculations. These observations cannot
establish a uniform error bound or minimax optimality.

The [regression suite](../benchmarks/test_discover.py) requires the
planned records and sample sizes and counts GELU and SiLU separately.
The screen uses the same libm functions for search and neighborhood
comparisons. The independent check instead brackets the two adjacent
binary32 inputs at thresholds 1/2, 1 and 2 with rational arithmetic.
For positive `x<3` it brackets `exp(−x)` and the integral from 0
to `x` of `exp(−t²/2)` with consecutive alternating-series partial
sums. The late terms decrease because the ratio is at most `9/(2n)`
at term `n`. It bounds π by Machin's identity and alternating
arctangent sums. All signs needed for squaring are checked. Thus
the six **real-function** decisions change across the claimed
boundaries. This test makes no statement about a particular rounded
library invocation or FP flags. An optimizer replacing comparison
of a rounded result needs the rounding cut for that result too.

The optional `--verify-lean AsIf.…` runs the project proof audit and
replays only a named project module and its imports with the pinned
checker. Failure propagates to the shell. A replay supplies no link
from a discovered candidate to a theorem. The JSON fields for candidate
proofs remain unverified. Use the [benchmark protocol](../benchmarks/README.md)
separately for changes in speed.

## Compiler cost archives

The [pass reader](../benchmarks/passes.py) distinguishes a new report
from a retained study. `--retained` requires the expected study, the
planned fixture and arm sequence, strict LLVM 23 timing columns and
labels, and a pinned digest of the entire canonical JSON object. This
also binds library and fixture digests, tool versions, revision and
observations. The [mutation tests](../benchmarks/test_pass_integrity.py)
include syntactically valid replacements as well as malformed records.
`--show` checks format on new reports without asserting a historical
identity. No hash authenticates a measurement or extends a speed
claim to a changed plugin.
