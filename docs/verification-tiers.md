# What a passing check establishes

The [hosted workflow](../.github/workflows/check.yml) runs on Ubuntu 24.04
x86-64. Its `check` job requires `unit`, `validate` (two suites), `math64` (three
shards), `replay`, `assemble`, `verify` (four suites), `sweeps` (six shards) and `cross`.
The [runner](../tools/ci.py) traces `make`, checks [completion
records](../tools/ci_receipts.py) under their own targets and rejects
missing checks, unexpected skips and ignored failures.
[The run guide](running.md#ci-tiers) gives the local equivalents.

## Jobs

| Job | Runs | A pass establishes | It does not establish |
|---|---|---|---|
| `unit` (10 min limit) | `tools/ci.py unit`, `tools/links.py` | Every named test in [the inventory](../benchmarks/tests.txt) ran and passed once under `python3 -O`. The [coverage index](claim-coverage.md) accounts for every claim and study page. Relative links and headings resolve. | Anything about kernels or proofs. External links are not fetched. |
| `replay` (30 parts, 180 min each) | [`tools/replay_shards.py`](../tools/replay_shards.py) | The modules of the part build without warnings, and the kernel replays them. | Anything about the modules of other parts, unless their jobs passed too. |
| `assemble` (120 min) | `make proof-coverage` on the combined replay artifacts | All modules import through the library root. Lake completes the build and the [axiom audit](../tests/Audit.lean) passes. | Kernel replay of modules outside the parts. |
| `verify`, `proofs` | `portable-proof` and `make replay REPLAY_SHARD=rest` | The kernel replays the modules that no part had and the generated BF16 certificates. [The generated execution statements](multi-arch.md#from-an-elf-symbol-to-an-execution-theorem) use the extracted object bytes. | That a theorem says what its documentation claims, or that the instruction model matches a CPU beyond the recorded observations. |
| `verify`, `real` | `make proof-real` | The modules under [`real/`](../real) build on top of Mathlib's downloaded modules, their [axiom audit](../real/Audit.lean) passes, the kernel replays them, and [the policy check](vector-policy.md) compares recorded replies with the proved strategies. | That Mathlib's own modules were replayed, or that the Lean definitions match the C source. |
| `verify`, `machine` | `make portable-images` | Changes to [selected machine-code proofs](machine-code.md) have the expected diagnostic or pass as predicted. | That every change fails for the right reason. Some original choices hit limits and are reported separately. |
| `verify`, `native` | `check` outside `portable-images` and `portable-math64` on supported CPUs. Otherwise `portable-backends` and the [supported additions](#when-native-checks-run). | The run log identifies which native tests ran. Model checks of [PTX](machine-code.md) and TPU code run on either path. | Any native execution on an unsupported runner, or measurements on accelerator hardware. |
| `validate`, `kernels` (60 min) | Baseline x86-64 targets of `portable-kernels` outside `portable-math64` | Portable C, compiler passes on fixtures and Vulkan shaders on llvmpipe agree with their references on the planned inputs. Scalar BF16 conversion covers all 2³² words. | Behavior of AVX-512 code, physical GPUs or other drivers. |
| `math64` (three shards, 120 min each) | `oracle-math64` with sanitizers in a separate build, then result faults and environment checks in dedicated shards | The [sampled comparisons](math64-lean.md), per-program counts, positive mutation diagnostics and completed calls match the [required records](../tools/ci.py). | Exhaustive coverage, or correctly rounded outputs in other rounding modes. |
| `validate`, `evidence` (60 min) | Every [listed reader](../tools/evidence.sha256) and `make lint` | Archived bytes, schedules and recomputed statistics match pinned digests. Ruff and ty pass using [locked versions](../uv.lock). | That a measurement happened or is accurate, or that current sources reproduce it. |
| `sweeps` (six shards, 45 min each) | `make llvm-sweeps` in parts | In 31 fixtures, code compiled with an as-if pass agrees with an unfolded scalar reference on every binary32 input. | Thresholds outside the fixtures, the accuracy of the reference, or arbitrary libm calls. |
| `cross` (15 min) | [`run-rvv.sh`](../tests/cross/run-rvv.sh), [`leaves.py`](../tests/cross/leaves.py) | All 41 leaves match scalar C under QEMU, for RV64 at VLEN 128, 256 and 512 with two `vl` policies and for AArch64. The driver blames the right leaf for each of 180 and 183 single-instruction mutants. | Behavior on physical RISC-V or Arm hardware, inputs outside the driver, or timing. |

No single job builds all of `AsIf` from scratch. In a [run of 2026-12-22](https://github.com/phongndo/as-if/actions/runs/51269478060)
with 52 of the 100 [math core proofs](math-core-lean.md), eight parts built 1,173 different
modules in 310 thread minutes, each counted once, and seven parts were cancelled at 60
minutes. Six of the eight had built one module at a time. The current
[workflow](../.github/workflows/check.yml) distributes the work over 30 parts
and caps each job at three Lean threads. On a hosted runner the
[resource check](../tools/ci.py) reduces that cap to fit the available
CPUs and memory. It budgets four GiB per simultaneous worker, reserves
one GiB for the rest of the system and refuses a build below eight
available GiB. A runner with under nine available GiB builds and replays
one module at a time. The replay budget allows for this slower path.
The machine-code tests share the same limit across their independent
Lean processes. A build can still exhaust a runner or its time budget.

The [combined proof job](https://github.com/phongndo/as-if/actions/runs/51768577089/job/160423943768)
spent about 38 minutes assembling and auditing the build, 37 on portable
checks and 37 replaying the remaining modules. It timed out in machine-code
tests. The four `verify` suites now start from the same assembled build,
rerun the audit and each have 180 minutes. The aggregate job requires
success from the assembler and the entire matrix. An assembly artifact
alone cannot substitute for replay.

Each numbered job [stages](../tools/lean_artifacts.py) only the outputs
it owns. It [checks the source digest](../benchmarks/test_replay_sources.py)
before building and at staging. A change reverted between these snapshots
can go undetected. The job records the modules actually replayed and the
hashes of all project objects they imported. Downloads
[fail on digest mismatch](https://github.com/actions/download-artifact/blob/9000827ccba6bdab643e8b6fd33ac0654aef8333/action.yml).
Assembly checks each file and requires byte agreement on common imports
before installing any file.
Lake builds the remaining modules. The assembler sends a SHA-256 digest of
the final inventory as a job output, separately from the archived files.
Each consumer checks that digest and the object inventory before and after
its suite. The [handoff tests](../benchmarks/test_lean_artifacts.py)
cover disagreement about a common import and replacing an object together
with its entry in the archive. The [workflow tests](../benchmarks/test_workflow.py)
check where the digest came from and which jobs require it. These checks
trust the builders, workflow service and Lean toolchain.

### What counts as a completed check?

The [standalone test inventory](../benchmarks/suites.txt) lists the suites
run through `benchmarks/unit.py --suite` under individual Make targets.
These include the
[translation checks](../tests/oracle/test_lean_defined64.py).
The source tier regenerates the value definitions and checks which C
programs the translator refuses. The proofs tier regenerates the
preconditions. Its negative cases have two different obligations.
For each edit to a real header, Lean must establish a specific
counterexample. For each edit to the generator or its primitives, at
least one expected answer must be wrong. The Lean kernel must verify
the disagreement. A type error or a failing build earns no credit.
Each edit has a test name.
Removing one from the table fails [discovery](../benchmarks/test_ci.py)
before the first proof runs.

For the [fused comparisons](refinement.md#follow-one-ir-module-through-both-checks),
the evidence job checks the archived solver answers offline.
The proofs job runs `make frozen-proof`. It regenerates the masked and
unmasked IR, checks their shared digests, proves each reflected comparison
and replays `CheckFrozen`. The [statement controls](../tests/llvm/frozen_controls.py)
must elaborate first and then fail the [independent audit](../tests/llvm/AuditFrozen.lean).
CI does not call Alive2.

The [expected machine reports](../tools/machine_reports.py) name the
required observations, including outcomes where a changed program
should still pass. The [runner](../tools/ci.py) checks each report
against its own Make target. A clean process exit with the last case
missing, or a matching report from an unrelated target, fails.

The workflow retains both build handoffs for one day. If a download
expires, rerun the workflow from its producers. Retrying a consumer alone
cannot recreate its inputs. Check the disk usage recorded at assembly
and before verification when diagnosing a failure during the Mathlib
download.

`make portable-proof` checks object and linked bytes and replays
[recorded Zen 5 outputs](../tests/isa/zen5.vectors) against the Lean model.
It also runs the [observation studies](methodology.md) and their independent
readers. Neither needs native AVX-512. The [object audit](../tests/isa/AuditObjects.lean)
checks source theorem references and full statement shapes. Its [controls](../tests/isa/leaf_controls.py)
compile genuine proofs of weaker or unrelated propositions and require
the audit to reject them. Compiling into a new directory prevents a dry
run from reusing old objects. The [QEMU archive](../tests/cross/leaves.json.gz)
has an [offline check](../tests/cross/leaf_record.py) in `evidence`.
It needs neither a cross toolchain nor executable permissions on the images.

## Larger-domain math tests

The [kernel job](https://github.com/phongndo/as-if/actions/runs/51768577089/job/160040264202)
reached the time limit while testing rounding modes. A [proofs
job](https://github.com/phongndo/as-if/actions/runs/51669410391/job/160221367893)
had already timed out in the same suite while testing result mutations.
Local `make check` and `make portable-kernels` both still include
[`portable-math64`](../tests/oracle/targets.mk). Hosted CI assigns each of
its checks to exactly one of the three required `math64` jobs. The
[plan checks](../benchmarks/test_ci.py) compare the union of the hosted
targets with the Make dependencies and reject missing or duplicate work.
These three jobs require AVX and FMA on every listed CPU. The drivers
use `-mfma`. Missing support or incomplete CPU information fails the job
before the first test.

The [mode driver](../tests/kernels/math64/modes.h) checks the processor's
rounding behavior and counts completed calls by function and environment.
Rounding both signs of one third fails to distinguish nearest from toward
zero. One tenth separates them. The [controls](../tests/kernels/math64/mode_controls.py)
repeat a mode, omit a mode, drop a counter increment and leave the wrong
control word active at a call.

The [detector ledger](math64-lean.md#what-detected-each-fault) names
the edit and diagnostic for every fault. Several edits leave every
numerical result correct. A numerical mismatch, a failed fast-path
guess, a leak and a watchdog each have their own acceptance rule.

## When native checks run

The `native` suite adds the remaining targets of `check` only if every CPU in `/proc/cpuinfo` lists
all features in `FEATURES` in [the runner](../tools/ci.py), including
`avx512_bf16` and `avx512_vnni`. Otherwise it prints a warning, lists the
omitted targets and can still pass. [Fallback tests](../benchmarks/test_ci.py)
check that AVX and FMA together enable `softmax-sweep`. BMI1, BMI2 and
LZCNT (Linux `abm`) in addition enable `oracle-scalar-sample`. The
inventory must cover every processor in the process affinity mask.
Missing or duplicate processor records disable both additions.

Hosted runners vary. The run at
`20ee2792` lacked AVX-512, while the next one did not. Read the job log
before citing a green run as AVX-512 evidence.

The 31 exhaustive fixtures used to be part of `make check`. The proofs jobs for
`75a79f76` on [2026-12-20](https://github.com/phongndo/as-if/actions/runs/50678814493)
and `0855ab6f` on [2026-12-21](https://github.com/phongndo/as-if/actions/runs/50890670513)
got CPUs with every feature, started the fixtures and were cancelled at the
45-minute limit. In the first run, those that finished and printed a time took 29 to
576 seconds each. A runner without the features skipped them with only the warning.
They now have their own job, which needs no AVX-512. A cancelled job supplies no
verdict.

## Which norm checks run

The [norm census](norm-cells.md) separates three experiments.

* `portable-kernels` runs `norm-cells`. It compares the enumeration with
  small exhaustive integer grids and replays selected binary32 cases,
  including rounding ties and collisions. `oracle-coverage` tests the
  reader and checks the saved counts and source digests.
* `check` on the full x86 feature set adds `norm-cells-live`, including
  AVX-512 and the second search on selected ranges. See the
  [quick checks](../tests/oracle/norm_quick.py) for the exact cases.
* The [full acquisition](running.md#norm-census) and the Linux and macOS
  library comparisons are offline experiments. No hosted job repeats
  the full enumeration. The Mathlib job checks the counting argument
  conditional on a complete enumeration.

## Which shift checks run

The [shift study](shift-guards.md) spans several jobs. `oracle-coverage`
and `evidence-math` check the saved full-domain run and recompute the
joint predictions, suites, [sharpness tests](guard-access.md) and
[cost tradeoffs](guard-mean.md).
`oracle-coverage` also tests the readers on altered records. When the
scalar features are available, `oracle-scalar-sample` rebuilds the
observers, repeats the pilot and executes the minimum vector suite
and adaptive strategies for all three reply formats with early refusal.
The Mathlib job
[checks the merged masks and branch choices](../tests/oracle/shift_questions.py)
against the [model](../real/AsIfReal/ShiftQuestions.lean) and
[proved strategies](../real/AsIfReal/ShiftMean.lean).
No hosted job repeats the full shift census.

## Vector math is checked by a record

No hosted job repeats the full [AVX-512 sweep](../tests/oracle/evidence/avx512-full.json).
The recorded clean build compared all 100 functions with the scalar core
on all 2³² inputs using 16 workers. Ordinary results agree by word.
NaNs must be quiet and otherwise agree only by class.

The [coefficient experiment](math-audit.md#four-errors-missed-by-two-test-suites)
edited only `atanhf`. Two sampled suites passed. The dedicated
[AVX-512 capture](../tests/oracle/evidence/vector-fault.json) and
[NEON capture](../tests/oracle/evidence/ports-full.json) show the same
four wrong words. The [fast regression](../tests/oracle/vector_fault.py)
now exercises the four packets on capable x86 hosts. The archive check
and the live packet test have [different failure criteria](../tests/mutation_diagnostics.py).

[`make oracle-coverage`](../tests/oracle/targets.mk) runs in the `kernels` suite on
every runner, and again in `make check`. It executes no AVX-512 math
function. Among other archives it checks:

- The interval ledgers for the 100 *scalar* functions, each covering every
  binary32 input of one recorded binary.
- The [record of the vector sweep](../tests/oracle/evidence/avx512-full.json),
  and the [two vector widths in vmath](../tests/oracle/evidence/vmath-full.json).
  The [shared recorder](../tests/oracle/sweep_record.py) ties a new run to an
  isolated build, command lines, source hashes, compiler and CPU. The readers
  check the archived counts and current sources. They do not rerun the sweep
  or establish that another compiler would produce the same result.
- The records of the [NEON, Metal and CUDA runs](../tests/oracle/evidence/ports-full.json)
  and of the [second reference](../tests/oracle/evidence/second-full.json), with the
  same limits.

`make math-core-avx512` samples 2¹⁸ inputs for 64 of the functions and times them.
It is a manual target.

## Not covered by any hosted job

- physical GPUs, Apple hardware, CUDA and TPU execution;
- real model weights. Tests that need them report an omission;
- controlled timings;
- [planted defects](../tests/mutations.py), `*-extended` targets and the
  detector, audio and llama.cpp studies.

## Reviewing an inventory change

[`ci-targets.txt`](../tools/ci-targets.txt) pins each reachable phony target with
digests of its prerequisites and unexpanded recipe.
[`byte-bindings.txt`](../tools/byte-bindings.txt) pins the object-byte checks.
After changing a target, inspect the difference on Linux x86-64 with the pinned
tools, review the underlying Make edit, then update the file.

```sh
python3 -BO tools/portable_bytes.py --list | diff -u tools/byte-bindings.txt -
python3 -BO tools/ci.py inventory | diff -u tools/ci-targets.txt -
```

A run also needs one trace per required recipe, the expected output line under
its own target, a zero exit status and no ignored Make error. Expanded variable
values, ordinary file targets and the branches inside a test are not pinned. A
pinned command can still run a defective test.

## Detector failures and controls

The cases below include accepted bad evidence, incorrect attributions and
valid runs that failed. Some controls caught the planted defect correctly.
The revision identifies the code under test. Changes to the evidence were
made in memory or in copies. These tests establish what a reader can
detect. They give no evidence of fabrication.

| Revision | Behavior under test | Observation | Check or fix |
|---|---|---|---|
| `f58634cd` | Discovery exited zero after a failed Lean build and dropped the SiLU error count. | Named a missing module, planted a nonzero count | [Exact records, exit status propagated](../benchmarks/test_discover.py) |
| `f58634cd` | The pass-cost reader accepted negative times and another study's file. | Replaced every timing line | [Strict columns, pinned study](../benchmarks/test_pass_integrity.py) |
| `f58634cd` | Generated BF16 modules held no declarations, so fresh replay checked nothing. | Listed the module constants | [Environment audit by name](../tests/llvm/AuditBFOne.lean) |
| `f58634cd` | One missing CPU feature skipped architecture-independent checks. | Read the tier plan | Portable tiers and an explicit warning |
| `13bf30fa` | The FMA reader ignored the function signature. | Swapped two arguments, 7 instead of 5 | [Argument order and attributes bound](../tests/llvm/odd.py) |
| `13bf30fa` | The ISA test passed on a blank line or one repeated instruction. | Fed both to the reader | [Pinned observation inventory](../tests/isa/x86_capture.py) |
| `13bf30fa` | The readout binding matched byte patterns in data. | Mocked a section table | [ELF and literal mutations](../tools/check_readout_controls.py), needs the pinned library |
| `b3a3dce7` | The proof audit passed with no matching sources on disk. | Ran it in an empty tree | [Names compared both ways](../tests/check_audit.py) |
| `63ec4e57` | The baseline ISA test needed optional `sahf`. | QEMU without `lahf_lm`, illegal instruction | Flags set with `shr`, disassembly checked |
| `2f6b01fe` | Byte extraction accepted sections that load no code. | Changed section type and flags | [Section, segment and symbol checks](../tools/test_text.py) |
| `f3ddf60a` | The byte check counted recipes instead of naming them. | Deleted one recipe after adding another | [Pinned bindings](../tools/portable_bytes.py) |
| `cb2c7bfb` | A shader without a store inherited the previous correct output. Any NaN passed. | Deleted `OpStore`, forwarded signaling NaNs | [Poisoned output, integer predicate](../tests/oracle/cube_controls.py) |
| `c1695b51` | The same missing store passed for `exp` and `log`. | Deleted the store, wrote zero | [Shader mutations](../tests/kernels/vulkan_explog_controls.py) |
| `279ab743` | Batch tests checked only row zero and an empty timed interval. | Dropped rows and the submission | [Every row, every submission](../tests/kernels/vulkan_llm_controls.py) |
| `01080fc9` | The decoder test missed a write to a future cache slot and a changed logit. | Mutated both stores | [Cache and logit checks](../tests/kernels/vulkan_autoreg_controls.py) |
| `c1695b51` | A benchmark arm that did no work kept the earlier output and won. | Synthetic clock, 100,000× | [Output poisoned before each call](../benchmarks/test_trial.py) |
| `12c0c4c9` | Identical weights hid missing packing and matrix advances. | Removed each in C | [Distinct tiles, omission controls](../benchmarks/nv_q8_omissions.py) |
| `01080fc9` | Deleting reader commands or a whole test class passed CI. | Kept 7 of 18 commands | [Pinned commands and test names](../benchmarks/test_ci.py) |
| `4186d16b` | A traced target with an empty or ignored recipe passed. | Used `@:` and `-false` | Recipe digests and output bound to each target |
| `b9477d08` | An archive accepted a 48-second block inside a 19-second session. | Edited one cell | [Clock totals checked](../benchmarks/test_record.py) |
| `2f87690f` | Two clocks for one window. The reader correctly rejected the session. | [Retained rejection](../benchmarks/evidence/nvq.rejected1.tar.gz) | Windows admitted by recorded timestamps |
| `242bea2d` | Ordinary shaders passed under strict names. | Removed `--strict` | [Modes and operations inspected](../tests/inference/strict_modules.py) |
| `96eae90a` | NVFP4 tests passed with direct paths disabled. | Skipped calls, wrote before rejection | [Each path returns its results](../tests/inference/inkling/test_q8.py) |
| `1c6a0dcc` | The compiler moved work outside the MXCSR interval. | Read the disassembly | [External calls](../tests/inference/nv_scale_probe.c), [scope reader](../tests/inference/inkling/scale_scope.py) |
| `59d1f095` | The scope reader confused two functions with one name. | A valid GCC build was rejected | Definitions keyed by address |
| `b7c15a42` | The work check inferred a kernel's interface from its name. | Renamed a stub | [Declared interface and oracle](../benchmarks/test_nv_q8_work.py) |
| `b864ed6b` | A negative control failed on a timeout, not the planted error. | Read the diagnostic | Exact diagnostic required, positive case first |
| `1fbd71b2` | The unit job rejected a complete run on GNU Make 4.3. | Ran the Ubuntu 24.04 binary | Both trace formats accepted |

Two general lessons follow. A digest identifies data and cannot authenticate the
experiment. A negative control must fail for the planted reason.

### Missing measurements and reader executions

The driver now writes the bitwise complement of the expected output before every
call, so an arm that writes nothing or only part of a buffer fails. It checks one
call at a time. It cannot count repetitions inside a call, so inspect the loop in
the linked timer. Studies before `c1695b51` lack the poison. No omission was found
in them.

### When a timing cannot fit in the session

The [archive reader](../benchmarks/record.py) checks that both clocks fit the
recorded session, that columns are unique and that CPU activity windows are
complete. The 143 paired archives at `b9477d08` pass. The 33 without thread wait
data cannot exclude scheduler contention. A consistent archive is plausible, not
authenticated.

## Recorded Vulkan results

These physical runs are outside CI. Host: Ryzen 9 9950X integrated GPU
(1002:13c0), Mesa 26.3.1.

### Physical result for CLM-010

At `4cda3242`, which still has the inherited shader instructions, both cube-root
shaders returned signaling NaNs unchanged on RADV. The first failure was
`7f800001 → 7f800001`. The shaders used `x+x` to quiet NaNs.

| Backend, shader | Smoke mismatches / 262,144 | Nonfinite mismatches / 16,777,216 |
|---|---:|---:|
| RADV, `cbrtf_cr` | 511 | 8,388,606 |
| RADV, `cbrtf_base` | 240,926 | 8,388,606 |
| llvmpipe LLVM 21.1.8, `cbrtf_cr` | 0 | 0 |
| llvmpipe LLVM 21.1.8, `cbrtf_base` | 239,669 | 0 |

The old reader accepted any NaN, so its zero count could not show a quiet result.

### Corrected Vulkan cube root

At `279ab743` both shaders set the quiet bit with an integer OR.
`make gpu-cbrt-all` compared all 2³² words per shader on the same GPU with fresh
output poison and [host midpoint checks](../kernels/cuda/root_check.h).

| Shader | Mismatches / 2³² | First mismatch | Signaling outputs |
|---|---:|---|---:|
| candidate | 0 | none | 0 |
| control | 3,946,393,628 | `00000001 → 26a1450e` | 0 |

SPIR-V SHA-256 for the candidate was
`32857aad7c1e664f56a955ed156b87d57803ba6973338e7232042d76a1a1a5fc`. This covers
that compiled pipeline. The rounding proof, other drivers and throughput remain
open. The control has a weaker contract. Its older error counts do not apply.

### Incomplete Vulkan model batches

At `01080fc9` the corrected batch tests passed on llvmpipe, RADV and strict RADV.
All eleven planted mutations failed for the expected reason. Each largest batch
compared every output word with scalar code: 131,072 for softmax (B=64), 8,192
hidden and 4,096 logit words for the transformer (B=16) and 16,384 for the
quantized dot (B=16). The references share model definitions, coefficients and
arithmetic choices with the shaders. These tests target execution and indexing.
Earlier reported rates need fresh evidence that the omitted work ran.
