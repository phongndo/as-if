# Run the checks

[Research guide](README.md) · [What a pass establishes](verification-tiers.md) · [Benchmark protocol](../benchmarks/README.md)

## Setup

Install Nix with flakes enabled. The *reference host* below is a Ryzen 9 9950X
running x86-64 Linux with an AMD integrated GPU.

```sh
nix develop          # or approve the checkout once with direnv allow
make doctor          # print and check the pinned tools
```

On a fresh Git clone run `jj git init --colocate` once. Only the benchmark drivers
need jj.

`nix develop .#cross` adds QEMU for the [cross-CPU probes](#cross-cpu-probes).
`nix develop .#oracle` holds only the compilers, FLINT and MPFR.
`nix develop .#alive` adds Alive2 and Bitwuzla for the [undefined-value check](refinement.md).

## Matching timed code

Three checks can be run offline from the pinned shell, without the
measurement machine.

```sh
python3 -BO tools/claims.py --replay 133d
python3 -BO tools/claims.py --replay 132f
python3 -BO tools/claims.py --replay 132e
```

The first two validate the paired [BF16](bf16-masked.md) and
[filter](ndimage-linked.md) experiments and check their displayed
tables. The third verifies why the first filter series failed the
clock check. It supplies no timings. Verify the [recorded partitions](line-queries.md)
separately with `python3 -BO tools/claims.py --replay 131m`.

The two earlier RMSNorm studies and the vector exponential use a
[common historical reader](../benchmarks/driver_history.py). It restores the pre-amendment calls to the UTC clock in memory before
checking the complete source against each historical manifest.
[Tests](../benchmarks/test_mean_evidence.py) require an exact match and
detect changes outside the four known edits. The new ending timestamp
cannot be reconstructed for the older recordings.

From the pinned shell, run `python3 -B benchmarks/timed_code.py` for the
offline checks on [BF16](bf16.md#which-routine-was-timed) and
[ordered sums](ordered-llvm.md). These check archive identities and symbol
sizes. The unit tier exercises the same checks, including damaged records.

On the reference Linux x86-64 host with AVX-512 BF16, build the Lean modules
with `make proof` and use the original outputs of `make bench-bf16 ordered-bench`
or identical rebuilds. Keep copies of archived builds before rebuilding.
Run `python3 -B benchmarks/timed_code.py --linked`. The check requires both
library layouts of both studies and `build/loop-optimized.o.body`. A different
build, missing file or unsupported processor leaves the linked check open.
The command runs one BF16 row per layout without timing it. The ordered
function is inspected on disk only.

## Quick checks

Run `make claim-review` to check every [claim classification](claim-coverage.md)
and its [inventory](../tools/claims.sha256). See the
[review procedure](../VERIFICATION.md#reviewing-a-finding) when it reports a change.

To follow one question from its statement into executable checks, run
the [observation studies](methodology.md) first.

```sh
python3 -BO tools/claims.py --show 124b
make observations
```

The [target](../tests/observations/targets.mk) builds the local imports
of [AsIf.Observations](../AsIf/Observations.lean). It compares the
[source plan](../tools/replay_shards.py) to Lake's recorded imports and
requires the checker to report every requested module exactly once.
An import-only file that is a namespace prefix is checked as source.
Run `python3 -BO tools/replay_shards.py --observations --list` to see the
requested names. Independent integer and decision-tree checks then
compare executable Lean traces with reference calculations.
The slice excludes Mathlib, the full-library audit and native kernel
tests. `make observation-oracles` runs the Python checks alone.

For [argmax after softmax](softmax-index.md), `make proof-real` discharges
the exponential hypothesis. `make softmax-check` compares the C program
on finite pairs, selected triples and denominator mantissas. The optional
`make softmax-sweep SOFTMAX_THREADS=4` tests all nonpositive shifted
arguments on an x86 host with FMA. This last domain is one argument wide.

Wall time varies substantially with proof coverage and cached builds.

| Command | Checks | Cost |
| --- | --- | --- |
| `python3 -B tools/links.py` | Relative links and headings | Local files only |
| `make bench-test` | Benchmark readers and CI logic | No builds or timings |
| `make proof` | Lean build and axiom audit | Hours from a cold cache |
| `make replay` | `make proof`, then replay every `AsIf` module. `REPLAY_SHARD=I/N` builds and replays one part, `rest` what the parts leave out | [30 hosted parts](../.github/workflows/check.yml) and `rest` |
| `make replay-fresh` | `make proof`, then single-process `leanchecker --fresh AsIf` | long, single-threaded |
| `make evidence` | Archived measurements, offline | No new measurements |
| `make check` | The native suite. Needs AVX-512 with BF16 and VNNI | not timed as a whole |

On Arm64, `make cpu cpu-all page-order` works with Clang and GNU Make.

## While a proof is open

`tools/beam.py` answers with goals, diagnostics and trial tactics from a warm Lean
server, so that an edit needs no build. See [lean-beam](lean-beam.md). It accepts no
proof, and `make proof` builds again every module that it saved.

## CI tiers

[What each job establishes](verification-tiers.md) lists the limits. Run a tier
in a separate clean checkout inside `nix develop`. The shard commands here
select the first part of each job.

```sh
python3 -BOu tools/ci.py unit
bash tools/ci.sh replay --shard 1/30
bash tools/ci.sh assemble
bash tools/ci.sh proofs
bash tools/ci.sh real
bash tools/ci.sh machine
bash tools/ci.sh native
bash tools/ci.sh kernels
bash tools/ci.sh math64 --shard 1/3
bash tools/ci.sh evidence
UV_PYTHON_PREFERENCE=only-system make lint
bash tools/ci.sh sweeps --shard 1/6
```

Hosted jobs reuse the [assembled build](verification-tiers.md#jobs). Each
`verify` suite can start locally without a download. Its first run builds
the needed modules from source. Use separate builds for baseline and native
flags. A passing `native` job on a CPU without the required instruction set
covers only the portable backends.

`make portable-math64` runs all three parts of the larger-domain math tests.
The local `check` and `portable-kernels` targets include them as well.
`make llvm-sweeps` runs all 31 exhaustive compiler fixtures and needs no AVX-512.
On a hosted runner a fixture can take [several minutes](verification-tiers.md#when-native-checks-run).

## Planted defects

[`tests/mutations.py`](../tests/mutations.py) plants one known defect at a time in
a private copy. It first runs a clean control for each target. A mutant counts
as caught only if that control passes and the output matches the specific
[diagnostic](../tests/mutation_diagnostics.py). A failed prerequisite or
unrelated error is inconclusive. CI checks the edit sites and classification
logic. The full run needs native AVX-512 BF16 and VNNI.

```sh
python3 -B tests/mutations.py --list
python3 -BO tests/mutations.py --self-test
python3 -B tests/mutations.py bf16-tie-run line-anchor
python3 -B tests/mutations.py --logs .local/mutation-review
```

Use a new or empty log directory. Inspect `index.jsonl` alongside the
merged output of the named control and mutant. To recheck one target,
pass its defect names and a new directory.

## Cross-CPU probes

The [word probe](cross-audit.md) and [leaf comparisons](multi-arch.md#execution-under-qemu)
use the cross shell. Run the archived checks in the default shell.

```sh
nix develop .#cross --command bash tests/cross/run-rvv.sh
nix develop .#cross --command python3 -B tests/cross/leaves.py
bash tests/cross/native.sh                   # AVX-512F x86-64 or AArch64
```

Append `zen5` or `m5` to the native command to compare with that machine's recorded
words. Initial FP state and NaN propagation can legitimately differ. For the
[TwoSum](addition-errors.md) and [TwoProd](product-errors.md) bytes run
`make eft-twosum-text eft-twoprod-text`. `make eft-twosum-abs-text` needs
AVX-512DQ.

```sh
python3 -BO tests/cross/leaves.py --test      # reports and plans only
python3 -BO tests/cross/leaf_record.py        # all retained trials, no QEMU
make portable-objects                         # instantiate each ELF execution theorem
make proof-real                               # includes the vector-length strategies
```

For the [focused policy check](vector-policy.md) after the Mathlib build,
run `python3 -BO tests/cross/vector_policy.py`. To reacquire the archive,
start from committed inputs with `08753d34` available in the local Git
history and `build/cross/leaves.json.gz` absent. Run
`nix develop .#cross --command python3 -B tests/cross/leaf_run.py`.
It adds comparisons with the previous C driver to the current runs.
It writes only the build copy. Inspect the sources, flags, images,
outputs and status codes before accepting a new archive. A fresh run
has its own timestamps. The live `leaves.py` command needs no history.

## Conversion and machine code

Follow the [BF16 example](bf16.md) through the [x86 proof](x86.md).

| Check | Command |
| --- | --- |
| Scalar bytes, register effects, every input | `make x86-text scalar-isa cpu-all` |
| Packed bytes and instructions, every input | `make row-text packed-isa packed packed-all` |
| Compiler lowering, object and shader hashes | `make lowering artifacts` |
| Linked bytes and archived Zen 5 outputs, no AVX-512 needed | `make x86-isa-record` |
| Instruction model against this CPU | `make x86-isa` |
| Archived Zen 5 states for the instructions of the Q4 tiles, no AVX-512 needed | `make x86-zmm-record` |
| The same inputs on this CPU | `make x86-zmm` |
| Changed instructions of the checks of quantized weights: the theorems have to fail | `make quant-defects` |
| Code of the AArch64 images against object files from Clang, no Mac needed | `make image64-arm64-object` |

## Arithmetic and compiler passes

`-ir` and `-proof` targets inspect compiler output. `-native` targets execute it.
`-all` and `-full` enumerate large domains.

| Study | Command |
| --- | --- |
| [Square roots](root.md) | `make root-ir root-proof root-native root-edges root-all` |
| [Comparison chains](chains.md) | `make chain-ir chain-proof chain-native` |
| [Quotients](divide.md) | `make divide-proof divide-isa divide-native promote-isa promote-all` |
| [Differences](difference.md) | `make difference-proof difference-isa difference-native difference-all` |
| [FMA rounding](odd.md) | `make odd-proof odd-shapes odd-native odd-isa` |
| [Single rounding](bfone.md) | `make bfone-census bfone-precision bfone-replay bfone-shapes bfone-native bfone-isa` |
| BF16 packing and loads | `make bfloat-pack bfloat-load` |
| [Frozen comparisons](refinement.md#follow-one-ir-module-through-both-checks) | `python3 -BO tests/llvm/frozen_record.py` checks the record offline. `make frozen-proof` regenerates the IR, checks the proof statements and replays them. The [solver command](refinement.md#when-a-second-freeze-changes-the-result) uses `.#alive`. |
| [Undefined values](refinement.md), an hour on 14 cores | `make plugin`, then `nix develop .#alive --command python3 -B tests/llvm/refine.py --seconds 600` |
| The same for the other passes, with z3 or Bitwuzla | the same with `refine_passes.py`. `--solver bitwuzla` selects the second solver, and `--only REGEX` some queries |
| [Lowering faults in LLVM](compiler-audit.md) | `make llvm-lowering math-contracts` |
| [Sums of integers](exact-reduce.md) | `make exact-reduce exact-reduce-extended`, and `make bench-reduce bench-knn` to compare outputs |
| [Vector `fmod`](fmod.md) | `make frem`, and `python3 -B benchmarks/frem.py loops --check` to compare outputs |
| [Running sums over rows](accumulate.md) | `benchmarks/numpy_accumulate/build.sh SRC` builds NumPy. Then `make numpy-accumulate`, and `python3 -B benchmarks/accumulate.py calls --check` |
| [Stable argsort in NumPy](stable-argsort.md) | `benchmarks/numpy_argsort/build.sh SRC` builds NumPy. Then `make numpy-argsort`, and `python3 -B benchmarks/argsort.py calls --check` |
| [Linear recurrences](lin-rec.md) | `make lin-rec lin-rec-extended`, and `make bench-linrec bench-wal` to compare outputs |
| [Rows side by side](row-nest.md) | `make row-nest row-nest-extended`, and `benchmarks/row_nest.py kernels --check` or `programs --check` to compare outputs |
| [Exact `mean` and `stdev`](exact-moments.md) | `make exact-moments`. `benchmarks/cpython/build.sh SRC` builds CPython for the benchmark |
| [Correlation in pandas](pandas-corr.md) | `benchmarks/pandas/build.sh`, then `tests/pandas_corr.py` and `tests/pandas_corr.py --defects`, run by the Python of that build |
| [Blocks of rows in LightGBM](lightgbm-predict.md) | `benchmarks/lightgbm/build.sh`, or `build.sh main` to test LightGBM's main branch too. Then `tests/lightgbm_predict.py`, with `--defects` and with `--own pass` for LightGBM's own tests, run by the Python of that build |
| [Dates in pandas](pandas-dates.md) | `benchmarks/pandas/build_dates.sh`, then `tests/pandas_dates.py` and `tests/pandas_dates.py --defects`, run by the Python of that build |
| [Dates as text in pandas](pandas-strftime.md) | `benchmarks/pandas/build_strftime.sh`, then `tests/pandas_strftime.py` and `tests/pandas_strftime.py --defects`, run by the Python of that build |
| [Ranking metrics in scikit-learn](sklearn-ranking.md) | `benchmarks/sklearn_ranking/build.sh`, then `tests/sklearn_ranking.py` and `tests/sklearn_ranking.py --defects`, run by both Pythons of that build |
| [Windows in each group in pandas](pandas-windows.md) | `benchmarks/pandas/build.sh`, then `tests/pandas_windows.py` and `tests/pandas_windows.py --defects`, run by the Python of that build |
| [Windows along one axis](rank-lines.md) | `benchmarks/rank_lines/build.sh`, then `tests/rank_lines.py` and `tests/rank_lines.py --defects`, run by the Python of that build |
| [Lines side by side in SciPy](ndimage-lines.md) | `benchmarks/scipy_ndimage/build.sh`, or `build.sh main` to test SciPy's main branch too. Then `tests/ndimage_lines.py`, with `--defects` and with `--own` for SciPy's own tests, run by the Python of that build |
| [Images packed into bits in SciPy](morphology-bits.md) | `benchmarks/scipy_ndimage/morphology.sh`. Then `tests/morphology_bits.py`, with `--defects`, with `--sanitize`, with `--own` for SciPy's own tests, with `--tool` and with `--memory`, run by the Python in `build/ndimage/venv` |
| [Output pixels side by side in SciPy](ndimage-zoom.md) | `benchmarks/scipy_zoom/build.sh`. Then `tests/ndimage_zoom.py`, with `--defects` and with `--sanitize` (`CC` names the GCC 14), with `--fused` (`CC` names a Clang), and with `--own` for SciPy's own tests, run by the Python of that build |
| [Boolean distances in SciPy](boolean-distances.md) | `python3 -B benchmarks/boolean_distances_screens.py` reads the exploratory record. No session ran, so there is no driver |
| [Distances in R](r-dist.md) | `python3 -B tests/kernels/r_dist_bits.py`, in part without R. `benchmarks/r_dist/build.sh` builds R for the rest |
| [Vector distances](array-tile.md) | `python3 -B tests/kernels/array_tile.py kernel SRC` with DuckDB's sources, and `defects` and `duck` |
| [PyTorch's random fills](torch-rng.md) | `benchmarks/pytorch/build-rng.sh`, then `tests/kernels/torch_rng.py` with `calls`, `inputs`, `refused`, `fork`, `flush`, `threads`, `own`, `macro`, `sanitize` and `defects`, run by the Python of that build |
| [Sorts on XLA's GPU backend](xla-sorts.md#repeat-it) | `benchmarks/xla_sorts/build.sh`, then `benchmarks/xla_sorts/inputs.py` and `check.py`, run by the Python of a JAX nightly build. No GPU needed |
| [Sorts in cuDF](cudf-sorts.md#repeat-it) | `benchmarks/cudf_sorts/batch.py`, run by Python 3.12 with cuDF 26.12.0. Needs an NVIDIA GPU |
| [Vector tanh, softplus, cbrt, erf, gelu](vmath.md) | `make vmath vmath-record`, `make vmath-all` for all 2^32 inputs, `make vmath-generate` to fit the tables again |
| [Distances](hypot.md) | `make hypot hypot-text hypot-ir hypot-native` |
| [Widened norms](hypot-audit.md) | `make hypot-widen hypot-midpoint hypot-midpoint-full hypot-preimages` |
| [Range reduction](reduction-windows.md) | `make reduction-windows` or [repeat both complete walks](#range-reduction) |
| [All widened midpoint cases](norm-cells.md) | `make norm-cells` and, on x86-64-v4, `make norm-cells-live`. See the [full run](#norm-census) |
| [Cube root](cbrt.md) | `make cbrt cbrt-all cbrt-ir cbrt-native` |
| [Exponentials, logarithms](explog.md) and [activations](actgate.md) | `make explog-ir explog-native actgate-ir actgate-native` |
| [Math functions](math-core-cr.md), sampled | `make math-core-cr math-core-avx512` |
| [Lean definitions](math-core-lean.md) of the functions against the C source and code | `make oracle-lean-source oracle-lean-core` |
| [Functions of 2⁶⁴ and more inputs](math64-lean.md) against MPFR and with sanitizers, in other rounding modes, planted defects, and their Lean definitions | `make oracle-math64 oracle-math64-defects oracle-math64-sanitize oracle-math64-modes oracle-lean-source64 oracle-lean-core64 oracle-lean-defined64` |
| Scalar functions, every input | `make math-core-cr-all` |

### Reciprocal of a rounded square root

[Study](staged-root.md). `make staged-grid` is an integer check for any host. The
rest needs AVX-512F.

```sh
make staged-grid
make staged-root staged-full lift-root lift-full
make up-inverse-ir up-inverse-native up-inverse-full
```

### Direct reciprocal square root

[Study](direct-root.md) and [contract](rsqrt-cr.md). The first line is portable.

```sh
make direct-seeds direct-midpoint-scan direct-oracle direct-mpfr direct-correction rsqrt-split force-sample
make direct8 direct16 direct-full wide-root-text wide-root-full   # AVX2+FMA, AVX-512
make unscaled8 unscaled16 unscaled-full converted8 subtracted8 direct-lifts-full
make rsqrt-cr rsqrt-cr-scalar rsqrt-cr-full force-full
python3 -BO benchmarks/force_cuda.py --exact
```

`make rsqrt-cr-full` repeats the scalar sweep and the first AVX-512
layout. Read the [all-lane record](rsqrt-cr.md#which-lane-saw-which-word)
with `python3 -BO tests/oracle/rsqrt_record.py`. To collect all layouts
and controls on the recorded Zen 5 host, commit the two source files
locally first and choose an unused path.

```sh
python3 -B tools/zlock.py --mode build -- python3 -BO tests/oracle/rsqrt_record.py --run build/rsqrt-lanes.json
```

### Direct x86 trials

`make bench-direct bench-direct-lifts` checks outputs without timing. To add the
[CORE-MATH source](https://gitlab.inria.fr/core-math/core-math/-/blob/df4d068f2408344133a0963b08b80ef6b0752fd2/src/binary32/rsqrt/rsqrtf.c),
set `CORE_RSQRT` to its local path. For timings follow
[the plan](../benchmarks/direct-x86-plan.md).

### Small-angle sine

`make proof` checks the [series and rounding results](tiny-sinpi.md). The optional
XLA comparison uses the [JAX shell function](#jax-word-audit):

```sh
make build/tiny-sine
jax_cpu tests/cross/jax_tiny.py
```

## Independent math reference

[The audit](math-audit.md) uses FLINT and MPFR. `make oracle-coverage` validates
the archived ledgers and does not rerun them.

| Check | Command |
| --- | --- |
| Ledgers, tables and generated proof obligations | `make oracle-coverage oracle-filters` |
| Midpoint controls, no FMA needed | `make oracle-trace` |
| Tables, serial orders, cases, tails and inverses | `make oracle-tables oracle-orders oracle-cases oracle-tails oracle-inverse` |
| [Scaled pairs](pair-scaling.md) | `make scale-df oracle-pairs` |
| Vector functions on the generated cases, x86-64-v4 | `make oracle-avx512` |
| Second reference for 64 functions, corpus and planted errors | `make oracle-second` |
| Failed and missing workers, Linux | `make oracle-thread-errors` |

To rerun intervals for one function, copy the binary first so later builds cannot
replace it. Endpoints are hexadecimal and exclusive on the right. Omitting them
requests all 2³² words. Repeat the command to resume. Add `--verify` to check a
finished run.

```sh
make build/oracle
run=$(mktemp -d build/softplus.XXXXXXXX)
cp build/oracle "$run/oracle"
python3 -B tests/oracle/sweep.py softplusf "$run/records" --binary "$run/oracle" \
  --begin 39ea0000 --end 39ea8000 --bits 13 --jobs 4
```

For a full function use `--bits 23` without endpoints, and `--archive FILE.gz` to
write a ledger. After an intentional table change run
`python3 -B tests/oracle/certificates.py --write`, then `make oracle-filters proof`.

After changing the scalar or AVX-512 math header, `make oracle-coverage` fails until
the [vector sweep](verification-tiers.md#vector-math-is-checked-by-a-record) is repeated and
archived. The sweep compares all 100 AVX-512 functions with the scalar core on every
input. The writer builds and runs in a private directory on an x86-64-v4 host.
Choose the worker count for that host. The unarchived `make oracle-vector-sweep`
also remains available.

```sh
make oracle-vector-controls
python3 -BO tests/oracle/vector_record.py --sweep 24
make oracle-coverage
```

For the [`atanhf` coefficient experiment](math-audit.md#four-errors-missed-by-two-test-suites),
the first command checks the archived runs offline. The rest need
x86-64-v4. The last command needs committed inputs and a new output path.
Six workers put the four expected failures in separate diagnostics.

```sh
python3 -BO tests/oracle/vector_fault.py
make oracle-vector-regression
python3 -B tests/mutations.py vector-coefficient atanh-packets
python3 -BO tests/oracle/vector_fault.py --sweep 6 --output build/vector-fault.json
```

`make oracle-port-controls` runs the CPU comparison controls for
the port and CUDA experiments on x86-64. `make oracle-cbrt-shift`
exercises the historical signed shift, the corrected binary and the
exact midpoint checks on Linux x86-64.

### Range reduction

Review the [recorded reduction prefixes](reduction-windows.md) without
compiling anything. The reader derives each interval from the stored
table and compares every row, including its first failures and counts.

```sh
python3 -BO tests/oracle/reduction_record.py
python3 -BO tests/oracle/reduction_record.py --table
python3 -BO benchmarks/unit.py --suite reduction_record
```

`make reduction-windows` checks the typed source, rejects changes to the
loops and caller guards and runs the directed queries in an optimized
build and a sanitizer build. On Linux x86-64, `make reduction-windows-full`
also walks both entire entry domains once per build. Run it with the
measurement inputs committed locally. The [runner](../tests/oracle/reduction_run.py)
checks them against the Git revision and writes `build/reduction-windows.json`.
Compare the `rows` array with the [archive](../tests/oracle/evidence/reduction-windows.json).
Timestamps and binary identities can differ. The archived `@` in a
compile command stands for the temporary build directory.

To inspect the emitted C, run
`python3 -BO tests/oracle/reduction_prefix.py --emit build/reduction-steps.h --controls`
after `make build`. See [the loop proof](../real/AsIfReal/ReductionBounds.lean)
and [the cost theorems](../real/AsIfReal/ReductionProbes.lean) under
`make proof-real`. A probe returns an intermediate integer result.

### Norm census

Start with `make norm-cells` for the [two-dimensional norm](norm-cells.md).
The small precisions use an unrestricted exponent range. On Linux
x86-64-v4, `make norm-cells-live` also runs the second search, exercises
mixed lanes and tests missing work. For an offline check of the pinned
records use `python3 -BO tests/oracle/norm_record.py`. Add `--recount`
to independently recompute the triple count, the last denominator,
the endpoints and the search population.

For the full comparison use Linux x86-64-v4 with the measured sources
in Git and the pinned shell. Use fresh paths for the two outputs.
Adjust the worker count for the host.

```sh
make build/norm-cells build/norm-view build/norm-mpfr build/norm-live build/norm-cross
python3 -BO tests/oracle/norm_run.py --jobs 16 --output build/review.json --table build/hits.bin
python3 -BO tests/oracle/norm_record.py build/review.json
python3 -BO tests/oracle/norm_extrema.py build/hits.bin
```

`make norm-cells-full` writes `build/norm-cells.json` and discards
the table. The extrema check requires the reviewed table digest.
Compare the two searches before relying on the loss counts. Verify
the first disagreement from raw words and check whether any host
disagreement differs from the cast. A different system library may
produce different answers.

To repeat the separate [CORE-MATH comparison](norm-cells.md#what-the-binaries-returned),
place a checkout of the [pinned source](https://gitlab.inria.fr/core-math/core-math/-/tree/df4d068f2408344133a0963b08b80ef6b0752fd2)
at `.local/refs/core-math` or pass its path below. Preparation checks
the revision and the source and preserves the license notice.

```sh
python3 -BO tests/oracle/norm_port.py prepare build/norm-port --core .local/refs/core-math
(cd build/norm-port && python3 -BO tests/oracle/norm_port.py run ../hits.bin ../host.json --jobs 12)
```

Run the second command on Linux x86-64-v4 or macOS arm64 with Clang and
Python. For a second machine transfer just the prepared directory and
the table within the approved scope. The archive reader checks the
[platform records](../tests/oracle/norm_record.py) alongside the census.

### Second reference

Use `make oracle-midpoints` for the six exact cut comparisons alone.
Use `make oracle-second` on Linux x86-64 to exercise the fixed corpus,
single-word errors and coverage controls. It also tests all the residual
signs and acceptance decisions on the [algebraic panel](algebraic-midpoints.md).
The [offline reader](../tests/oracle/second_record.py)
requires no build. To repeat the [full comparison](math-audit.md#a-second-reference-for-the-other-64-functions)
on Linux x86-64-v4, start in a clean checkout with the measured sources
in Git. Use a separate path for review.

```sh
make build/oracle-second-v4
python3 -BO tests/oracle/second_record.py --sweep -j 18 build/second.json
python3 -BO tests/oracle/second_record.py build/second.json
```

The writer checks the measured sources against `git rev-parse HEAD`
or an explicit `--revision`, compares a private build with the Make
output and checks the candidate object against the scalar build plan.
Inspect each function's six counts, quiet NaNs, raw interval sums,
sample counts and maximum-error witnesses. Check the second set of
counts for the six integer boundary tests, including the two signed
unit-leg ties and the absence of any other equality. Where a count changed,
identify the cause before accepting the record. `make oracle-second-sweep`
writes directly to the tracked path with the default worker count.
After reviewing an acquisition, install the complete record, update the
reader's archive digest, compare the new receipt with CI and rerun
`make oracle-coverage`. The [claim review](../VERIFICATION.md#reviewing-a-finding)
and evidence inventories must reflect any changes.

### Port sweeps

[ports_run.py](../tests/oracle/ports_run.py) builds private copies, runs
the full domain and each fault and records the commands, statuses,
timestamps and object hashes in `capture.json`. Use a clean checkout at
the same revision on each host and fresh output directories. Run the
first command on Linux x86-64 with FMA, and the other two on Apple
silicon with Xcode. Adjust thread counts to the host.

```sh
revision=$(git rev-parse HEAD)
python3 -BO tests/oracle/ports_run.py x86-64 build/x86 "$revision" --threads 22
python3 -BO tests/oracle/ports_run.py neon build/neon "$revision" --threads 16
python3 -BO tests/oracle/ports_run.py metal build/metal "$revision"
```

For CUDA, use an existing [private T4 session](#private-colab-runs).
Keep the entire transcript, including the bundle manifest and controls.

```sh
python3 -BO tests/colab/bundle.py math-core > build/math-core.py
colab exec -s "$session" -f build/math-core.py > build/ports-cuda.txt
```

Gather the three captures and the transcript in `build` on one host.
Use a new record path. Supply the UTC day of the CUDA measurement as
`cuda_date`. The reader compares the reported sums and the results of
the planted faults.

```sh
for host in x86 neon metal; do
    python3 -BO tests/oracle/ports_record.py --record build/ports-full.json \
        --collect "build/$host/capture.json"
done
python3 -BO tests/oracle/ports_record.py --record build/ports-full.json \
    --cuda "$cuda_date" "$revision"
python3 -BO tests/oracle/ports_record.py --record build/ports-full.json
```

Review the commands, outputs and control failures before replacing
`ports-full.json` and `ports-cuda.txt` together. The legacy `--write`
option takes plain logs for local comparisons. The tracked record
requires the capture metadata.

### Raw CPU and GPU words

The [NaN study](nan-messages.md) checks a stronger contract. Run
`make oracle-coverage` to read all archives on Linux. Repeat the
[parity calculation](../tests/observations/nan_message.py) with
`python3 -BO tests/observations/nan_message.py --table`. For
[packet bounds](nan-packets.md) and [field deadlines](public-fields.md)
run the following. The first command checks the finite controls. The
others expose an allocation certificate and compare writing schedules.

```sh
python3 -BO tests/observations/nan_packet.py
python3 -BO tests/observations/nan_packet.py --packet 32 1 8 --explain
python3 -BO tests/observations/nan_packet.py --marked 32
make proof-real
```

For a new M-series measurement with Xcode, leave `build/apple-direct`
absent. The recorder builds a private copy, checks exit codes, then
compresses the control and sweep rows together.

```sh
python3 -BO tests/oracle/apple_capture.py build/apple-direct "$(git rev-parse HEAD)"
python3 -BO tests/oracle/apple_direct.py build/apple-direct/apple-direct.gz
python3 -BO tests/oracle/packet_capture.py build/apple-packet "$(git rev-parse HEAD)"
python3 -BO tests/oracle/packet_record.py build/apple-packet/packet-metal.json
```

For a new T4 experiment use the existing session with a separate
bundle. The CPU in this experiment is the VM's x86 host. Keep enough
time for its serial `sinf` and `logf` comparisons.

```sh
python3 -BO tests/colab/bundle.py nan-words > build/nan-words.py
colab exec -s "$session" --timeout 2400 -f build/nan-words.py > build/nan-words.txt
python3 -BO tests/oracle/cuda_words.py build/nan-words.txt
```

An explicit path tests a new transcript against the predictions. Without
a path the readers check the retained captures. Keep any refutation and
the original predictions when testing a new device or compiler.

### Fixed math regressions

`make oracle-scalar-regression` needs no FMA. `make oracle-regression` adds
AVX-512, and `make oracle-recheck` recomputes the expected words with FLINT.

### Compare scalar builds

`make oracle-compare-control` tests the comparator and
`python3 -BO tests/oracle/crosscheck.py --archived` checks the retained result.
A fresh run rebuilds the historical programs from
[reviewed patches](../tests/oracle/revisions.py):

```sh
python3 -BO tests/oracle/revisions.py
run=$(mktemp -d build/revisions.XXXXXXXX)
python3 -BO tests/oracle/crosscheck.py "$run/shards" "$run/comparison.gz" --jobs 14
```

The [direct x86 comparison](scalar-words.md) additionally checks an
instrumented translation unit and the mapped image. Use Linux x86-64
with AVX, FMA, BMI1, BMI2 and LZCNT for the sample and acquisition.
Run from a committed checkout. Pick an absent directory and set the
worker count to fit the host. The reader alone needs no native run.

```sh
make oracle-scalar-sample
python3 -BO tests/oracle/scalar_words.py --acquire build/scalar-audit \
  --revision "$(git rev-parse HEAD)" --jobs 8
python3 -BO tests/oracle/scalar_record.py build/scalar-audit/scalar-words.json.gz
```

### Shift policies

Read the archived [shift experiment](shift-guards.md) on any supported
host. The first command checks sources, input summaries and independent
predictions. The second constructs the minimum suites. The [cost search](guard-mean.md)
recomputes the tradeoff between mean and maximum questions. The
[layer analysis](guard-access.md) checks when the lower bound can be
met. The vector check constructs competitors for each active policy.

```sh
python3 -BO tests/oracle/shift_record.py
python3 -BO tests/oracle/shift_tests.py
python3 -BO tests/oracle/shift_costs.py
python3 -BO tests/oracle/shift_layers.py
python3 -BO tests/oracle/shift_vector_plan.py
python3 -BO tests/observations/guard_mean.py
python3 -BO tests/observations/accessible.py
python3 -BO tests/observations/positive.py
python3 -BO benchmarks/unit.py --suite shift_record
python3 -BO benchmarks/unit.py --suite shift_costs
```

For a live check on Linux x86-64 with the
[scalar feature set](verification-tiers.md#when-native-checks-run) run
`python3 -BO tests/oracle/shift_cases.py`. It checks the sample, fixed
suite and adaptive strategies for all three reply formats.
`make proof-real` checks the merged question set and its three
schedules against the Lean proof. To renew the census, run the pinned toolchain
at a committed revision, with an absent destination and a suitable
worker count. The full run always includes the sample and controls.

```sh
python3 -BO tests/oracle/shift_sweep.py --acquire build/shift-census \
  --revision "$(git rev-parse HEAD)" --jobs 8
python3 -BO tests/oracle/shift_record.py build/shift-census/shifts.json.gz \
  --census > build/shift-census/shifts.tsv
python3 -BO tests/oracle/shift_tests.py build/shift-census/shifts.json.gz \
  --suites > build/shift-census/shift-suites.json
diff -u tests/oracle/evidence/shifts.tsv build/shift-census/shifts.tsv
diff -u tests/oracle/evidence/shift-suites.json build/shift-census/shift-suites.json
```

Compare the complete reports before accepting a renewal. Check the
source manifest, builds, time interval and machine independently.
A changed input can require new source bounds and new proof obligations.

### Loss rounding controls

`make loss-orders one-plus` checks [the loss study](ordered-loss.md).
`make one-plus-full` runs every length through 65,536 classes.

### Binary32 exponential

[Study](vector-exp.md). The first line needs no AVX. The second needs AVX2, FMA
and AVX-512VL.

```sh
make expf-design expf-ledger
make expf-panel
```

A fresh census needs the pinned Linux build with glibc 2.44-57 and writes about
2.1 GiB of tiles. Both long steps accept `--resume`.

```sh
make -j2 expf-binaries build/expf-oracle
python3 -BO tests/kernels/expf/generate.py --jobs 2
python3 -BO tests/kernels/expf/collect.py build/expf-run --jobs 2
python3 -BO tests/kernels/expf/ledger.py --stage build/expf-run --output build/expf-review.gz
```

## Ordered reductions

### Ordered RMSNorm

[Study](ordered-mean.md). No model needed.

```sh
make mean-portable scale-portable
make mean-extended scale-extended            # AVX2, AVX-512, GCC, sanitizers
```

### Ordered signed reductions

[Study](ordered-sums.md). `signed-portable` always uses the split guard.
`signed-extended` adds GCC, sanitizers and all four contraction masks.

```sh
make signed-portable signed-faults
make signed-avx2 signed-avx512 signed-extended
make signed-llvm signed-llvm-extended        # x86-64 Linux, pinned LLVM
```

### Ordered compiler trial

[Study](ordered-llvm.md). `ordered-llvm-extended` executes x86-64-v3 and znver5
code. To try the pass on other source, give Clang `-fpass-plugin=build/OrderedMean.so`.

```sh
make ordered-llvm ordered-llvm-extended
```

## Detection and audio

[Detector](nms.md) and [audio](rms.md) studies. The fetch targets download pinned assets.

| Check | Command |
| --- | --- |
| Intersection over union, audio thresholds | `make iou-isa iou-all rms-isa rms-all` |
| Detector inputs, Python 3.14 on x86-64 Linux | `make nms-fetch detector-fetch detector-capture` |
| Suppression and detector outputs | `make nms-check detector-check` |
| FFmpeg graphs | `make ffmpeg-build speech-fetch`, then `make -j2 ffmpeg-check` |

## Batched inference

These need the [external library and BF16 model](llama.md) from
`make llama-build smol-fetch`.

| Study | Command |
| --- | --- |
| Converter | `make ggml-rows smol-check` |
| [Batching and order](matrix.md) | `make matrix-check panel-isa matrix-ubsan matrix-sweep` |
| [Dot tiles](x86.md), no model | `make dot dot-isa dot-text tile-isa merge-all fixed fixed-isa fixed-ubsan` |
| Tiles against ggml | `make ggml-dot library-isa fixed-library` |
| [Greedy decoding](greedy.md) | `make greedy-isa greedy-native greedy-check greedy-sanitize` |
| [Retained state](retained.md) | `make retained-check retained-sanitize retained-swaps rejected rejected-sweep` |
| [Workers](team.md) | `make team-isa team-native team-check team-asan` |
| [Final scores](readout.md) | `make readout-isa readout-bindings readout-certs readout-check readout-sanitize` |

## Transformer kernels

No weights are needed except where noted. `make inkling-portable` and the
`-portable` targets run on baseline x86-64.

| Study | Command |
| --- | --- |
| Normalization | `make llm-rmsnorm rmsnorm-text llm-layernorm layernorm-text` |
| Quantized dots, block, decoding | `make llm-quantdot quantdot-text llm-transformer llm-autoreg` |
| [Attention scaling](attention-boundary.md) | `make scale-down scale-down-classes` |
| [Low precision, routing, training](frontiers.md) | `make llm-frontiers sci-linalg scientific-cpu scientific-reject` |
| [Reduction trees](projection-order.md) | `make reduction-order` |
| Page walk | `make page-order attention-isa` |

### Q4 column projections

[Study](q4-columns.md). `make q4-limits` needs a baseline CPU and `make q4-columns`
needs AVX-512 VNNI. `make smol-columns bench-columns` also needs the
[Q4_0 file](#smollm2-weights).

### Expert dots and byte lookups

[Rounding orders](inkling-dot.md) and [the permute pass](byte-lookup.md). The first
line executes no AVX-512. The others need VNNI, VBMI and F16C.

```sh
make nvfp4-portable nvfp4-scope byte-lookup-llvm nv-byte-objects pin-mir pin-decoded
make nvfp4-vnni nvfp4-direct byte-lookup-native nv-byte-native pin-status grid-scale-mx
make nvfp4-peak-all
```

Replaying the physical answers needs the private batch from the
[Inkling recorder](#inkling-2-mini) and a trusted ggml CPU library:

```sh
f=tests/inference/inkling
python3 -BO $f/ggml_probe.py "$lib" --batch "$root"/q8pilot.batch "$root"/q8pilot."$backend"
python3 -BO $f/test_positions.py "$backend" "$lib"
python3 -BO $f/test_q8.py direct build/nvq8-direct --physical "$root"/q8pilot.{batch,apple,amd}
python3 -BO benchmarks/nv_q8_evidence.py --current-kernels --full "$root"
```

`backend` is `apple` for `libggml-cpu-apple_m4.so` or `amd` for `libggml-cpu-zen4.so`.

## SmolLM2 weights

The Q4_0 checks expect `.local/refs/smol-q4_0.gguf`. The helper converts the
pinned BF16 file and checks both SHA-256 digests.

```sh
make llama-build smol-fetch
bash tools/prepare-smol.sh
make smol-weights
```

Some tests skip the model when the file is absent and print a message.

| Study | Command |
| --- | --- |
| Generation on CPU and Vulkan | `make llm-smol gpu-smol` |
| [Sampling](sampling.md) | `make llm-sampling` |
| [Paged attention](paged-attention.md) | `make llm-paged-attn llm-smol-serve` |

### Inference words

The [inference audit](inference-audit.md) compares complete traces.
`PYTHON=$PWD/.local/jax/bin/python sh tests/inference/check-jax.sh` runs the
repaired JAX drivers after `make build/smol-words`. It needs both model files.
`bash tests/inference/history.sh` replays the inherited failures and needs
`75a79f76` in the Git history.

### Physical model traces

`make inference-vulkan` compares every recorded word on the AMD GPU with the C
driver. `LP_NUM_THREADS=2 make inference-soft` uses llvmpipe. A failure can leave
an earlier `build/inference-*.words` in place, so check the exit status.
`make smol-device-controls` tests missing stores and `make smol-trace-controls`
needs no weights.

### Prompt and schedule comparison

`make smol-alias inference-vulkan` builds the drivers. The
[audit](inference-audit.md#replay) has the commands for prompts, prefill schedules,
padding and other compilers.

### Rotary key intervention

`make smol-intervention` replays the
[single-key change](inference-audit.md#an-invisible-rotary-key-can-change-a-later-decision).
`make smol-contraction` applies only to the pinned Clang on Zen 5.

### Page selection

`make page-compiler-repro` isolates the
[compiler fault](inference-audit.md#page-selection-after-loop-vectorization) and
exits nonzero when the result is wrong. The [audit](inference-audit.md#replay) has the
commands for the inherited headers.

### Smol paged replay

```sh
make smol-weights llm-paged-attn build/test-llm-smol-serve
build/test-llm-smol-serve .local/refs/smol-q4_0.gguf --trace build/sampled.bin
sha256sum build/sampled.bin
```

### Finite draw replay

[Arithmetic](sampling.md) and [conditional paths](sampling-paths.md). No weights are
needed here. The seed runner resumes completed partitions.

```sh
make smol-coupled smol-law smol-seeds smol-translation translation-all translation-mpfr
python3 -BO tests/inference/joint.py tests/inference/evidence/held.json.gz
python3 -BO tests/inference/seeds.py --sweep build/seed-intervals
python3 -BO tests/inference/seeds.py --sweep build/direct-intervals --plain
cmp build/seed-intervals/seeds.txt build/direct-intervals/seeds.txt
```

Regenerating the conditional data needs the 8B weights. See
[the Qwen3 replay](qwen.md#replay).

## Qwen3 replay

`make check-dot16 qwen-ledger` checks the retained logs offline.
`python3 -BO tests/inference/qwen/ledger.py --sources` also checks file hashes
against the historical commits. Running the probes needs about 29 GB of public
weights and a separate Python environment. See
[the study's replay section](qwen.md#replay).

### Exact head replay

[Study](exact-head.md). `make head-test` needs no weights. The screen of recorded
states needs the 8B files and is part of [the Qwen3 replay](qwen.md#replay).

## Inkling 2 Mini

`make inkling-portable` runs the synthetic checks for [the study](inkling.md). The
physical run needs an Apple M5 Pro, the
[pinned GGUF](https://huggingface.co/ggml-org/Inkling-2-Mini-GGUF/tree/0bdc580634ceac4c4d921f452777bf44228de9af)
as `MODEL`, llama.cpp 1.1.1 build 12977 (`1579b02`) with Metal as `INC` and `LIB`,
and 8 GiB of private scratch space. Use a new output directory each time.

```sh
umask 077; mkdir -p .local/inkling
f=tests/inference/inkling; root=.local/inkling/replay1
clang++ -std=c++17 -Wall -Wextra -Werror -O2 -fno-fast-math -ffp-contract=off \
  -isystem "$INC" $f/trace.cpp -L"$LIB" -Wl,-rpath,"$LIB" -lllama -lggml -lggml-base -o .local/inkling/trace
python3 -BO $f/record.py .local/inkling/trace "$MODEL" "$root"
python3 -BO $f/study.py "$root"
python3 -BO $f/rms.py "$root"
```

`study.py` checks the result against the committed receipt. For expert arithmetic,
`weights.py --plan` prints the byte ranges and digests to place in a private `SLICES`
directory:

```sh
python3 -BO $f/weights.py --slices "$SLICES"
python3 -BO $f/experts.py MTL0 "$root"/ink-metal{18,10,15,06,20}
python3 -BO $f/experts.py CPU "$root"/ink-cpu{17,10,15,06,20} --slices "$SLICES" --batch "$root"/q8pilot.batch
```

## GPU checks

llvmpipe targets run on any x86-64 Linux host in the shell. Hardware targets select
the AMD RADV driver. See [the GPU study](gpu.md).

| Check | llvmpipe | AMD hardware |
| --- | --- | --- |
| BF16 conversion | `make gpu-soft` | `make gpu-amd gpu-isa gpu-capture gpu-all` |
| Shader interpreter, proof and archived runs | `make shader-check gpu-evidence` | |
| Distances | `make gpu-hypot-soft` | `make gpu-hypot gpu-hypot-isa` |
| Cube root | `make gpu-cbrt-soft` | `make gpu-cbrt-special gpu-cbrt-all` |
| Exponential, logarithm | `make gpu-explog-soft` | `make gpu-explog` |
| Transformer kernels | `make gpu-model-controls gpu-llm-soft gpu-transformer-soft gpu-quantdot-soft gpu-autoreg-soft` | `make gpu-llm gpu-transformer gpu-quantdot gpu-autoreg` |

### Sparse RMSNorm

`make gpu-rmsnorm-soft` and `make gpu-rmsnorm` compare with the integer reference.
The [audit](inference-audit.md#replay) shows the inherited shader failing on RADV.

### Vulkan unary words

`make rn32-vulkan rn32-vulkan-soft` samples the square root and reciprocal helpers.
The [audit](inference-audit.md#replay) has the loop over every input.

### Strict Vulkan inference

`make llm-spirv-strict` validates the modules. `make gpu-llm-strict` runs synthetic
tests and `make inference-strict` compares the pinned model. Both need
`VK_KHR_shader_fma`, which llvmpipe 26.3.1 lacks.

## Accelerators

### Accelerator records

These need no accelerator. [Limits](accelerators.md) apply even when they pass.

```sh
make scale-sources scale-cuda-host cuda-ptx-check tpu-dryrun colab-check
make cuda-pilot-record root-probe root-mpfr
python3 -BO benchmarks/direct.py --current
python3 -BO benchmarks/force_cuda.py --current
python3 -BO benchmarks/cubic.py --current
```

After changing an embedded header, run `python3 -B tools/gen_cuda_math_sci.py` or
`python3 -B tools/gen_colab_notebooks.py`, inspect the diff and repeat the checks.

### Accelerator scaling

[Audit](attention-boundary.md). `make scale-cuda-host` compiles the CUDA sources for
the host, `make scale-vulkan` uses RADV and `make scale-vulkan-soft` uses llvmpipe.
For XLA run `make build/scale-reference`, then
`jax_cpu tests/cross/scale_jax.py`.

### Private Colab runs

A physical CUDA or TPU run needs an authenticated Colab account and costs compute
units. `make colab-setup` installs the CLI. Review the program before uploading it.
On NixOS, set `WEBSOCKET_CLIENT_CA_BUNDLE` and `SSL_CERT_FILE` to the system CA bundle.

```bash
set -eu; umask 077
part=force                                   # or direct
d=$(mktemp -d "build/$part.XXXXXXXX"); s="asif-$(basename "$d" | tr . -)"
python3 -BO tests/colab/bundle.py "$part" >"$d/program.py"
python3 -BO tests/colab/bundle.py "$part-request" >"$d/asif-$part.request"
colab usage
(
  colab new -s "$s" --gpu T4
  trap 'colab stop -s "$s"' EXIT
  colab upload -s "$s" "$d/asif-$part.request" "asif-$part.request"
  colab exec -s "$s" --timeout 360 -f "$d/program.py" >"$d/t4.txt"
  awk '$1=="piece" {print $2}' "$d/t4.txt" >"$d/pieces"
  while read -r name; do
    [[ $name =~ ^asif-$part-(times|code|check|output)\.[0-9]{2}$ ]]
    colab download -s "$s" "$name" "$d/$name"
  done <"$d/pieces"
)
colab sessions; colab usage                  # confirm the runtime is gone
python3 -BO tests/colab/transfer.py assemble "$d" "$d/t4.txt" --part "$part"
```

Then run `benchmarks/direct.py --capture "$d"` or
`benchmarks/force_cuda.py --capture "$d"`. The [cubic pilot](staged-root.md) uses part
`cubic`, uploads `asif-cubic-probes.bin` from `tests/cross/trees.py --write FILE`
instead of a request, and accepts `asif-(scores|cubic-times|cubic-code)`. Parts `pilot`
and `jax` are for `colab run --gpu T4` and `colab run --tpu V5E1`. These checks cannot
authenticate where a log came from.

### JAX word audit

[Study](jax-audit.md). Create the CPU environment once with CPython 3.14.

```sh
uv venv --no-project --python "$(command -v python3)" .local/jax
uv pip install --only-binary :all: --python .local/jax/bin/python -r tests/training/requirements.txt
jax_cpu() {
  JAX_PLATFORMS=cpu OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 \
    XLA_FLAGS=--xla_cpu_enable_fast_math=false .local/jax/bin/python -B "$@"
}
make cross-reference build/oracle.vectors build/scientific.words
PYTHON=.local/jax/bin/python JAX_PLATFORMS=cpu bash tests/training/check-jax.sh
```

### Scientific reference replay

[Study](training-audit.md). `make scientific-reference` compares the CPU kernels with
MPFR and writes `build/scientific.words` for the Apple and JAX checks.

## Apple silicon

These need macOS with the Xcode Clang and a Metal device. Copy the generated input
from the Linux host at the same revision and compare its SHA-256. They were not
rerun for this guide.

```sh
mkdir -p build
cc_host() { clang -std=c11 -O3 -mcpu=native -Wall -Wextra -Werror -fno-fast-math -ffp-contract=off -fno-lto -pthread "$@" -lm; }
cc_metal() { clang -O3 -mcpu=native -fobjc-arc -fno-fast-math -ffp-contract=off -framework Foundation -framework Metal "$@"; }
```

| Check | Build | Run |
| --- | --- | --- |
| Math functions | | `sh tests/oracle/check-apple.sh tests/oracle/regression.vectors` |
| Scientific words | `cc_metal tests/kernels/metal_scilin_det.m -o build/scientific-metal` | `build/scientific-metal kernels/metal/asif_math_core_cr.metal build/scientific.words` |
| Scaled pairs | `cc_metal tests/oracle/pairs.m -o build/metal-pairs` | `build/metal-pairs <build/scale.pairs` |
| Attention scaling | `cc_metal tests/cross/scale_metal.m -o build/metal-scale` | `build/metal-scale` |
| RMSNorm rows | `cc_metal tests/kernels/metal_llm.m -o build/test-metal-llm` | `python3 -B tests/cross/rms_rows.py build/test-metal-llm kernels/metal/asif_llm.metal` |
| Model trace, host | `cc_host tests/inference/trace.c -o build/smol-words` | `python3 -B tests/inference/replay.py --write build/arm.words` |
| Model trace, Metal | `cc_metal tests/kernels/metal_llm_smol.m -o build/metal-smol` | `build/metal-smol .local/refs/smol-q4_0.gguf kernels/metal/asif_transformer.metal --trace build/metal.words` |

Compare traces with
`python3 -B tests/inference/replay.py --compare build/arm.words build/metal.words`.

## New timings

Follow [the protocol](../benchmarks/README.md) and the study's plan. A trial needs
the reference host's topology, a clean jj working change, a quiet machine and a new
output directory. The build targets check outputs and take no timings.

| Driver | Build |
| --- | --- |
| `benchmarks/staged.py`, with `--inverse`, `--late` or `--lift` | `make bench-staged bench-inverse bench-late bench-lift` |
| `benchmarks/direct_x86.py`, with `--core` or `--lifts` | `make bench-direct bench-direct-lifts` |
| `benchmarks/exp_trial.py` | `benchmarks/exp_build.py --core FILE` |
| `benchmarks/columns.py`, with `--link` | `make bench-columns` |
| `benchmarks/mean.py` | `make mean-bench GGML_INCLUDE=DIR` |
| `benchmarks/ordered.py` | `make ordered-bench GGML_INCLUDE=DIR` |

```sh
python3 -uBO benchmarks/staged.py --late --cpu 14 --out build/late-run
python3 -BO benchmarks/record.py build/late-run --save build/late-run.tar.gz
```

The `exp`, `mean` and `ordered` fixtures come from a private Inkling capture.

## Historical failures

These report the old defect in a separate worktree at the given revision:
`make oracle-cases` at `7804b6f1`, `make oracle-tails` at `58b7816c`,
`make scale-cuda-host scale-vulkan-soft` at `31033766`, and
`python3 -BO tests/oracle/trace_midpoints.py build/oracle --expect-gap` at `466f3c73`
after `make build/oracle`. See the [math audit](math-audit.md) and
[scaling audit](attention-boundary.md).
