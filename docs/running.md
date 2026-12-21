# Run the checks

[Research guide](README.md) · [Benchmark protocol](../benchmarks/README.md) · [Claim register](claim-register.md) · [Critical assessment](critical-assessment.md)

## Start with the proofs

From the repository root with Nix flakes enabled, run

```sh
nix develop --command make proof
```

The first run downloads the pinned toolchain. This builds the Lean library
and runs the axiom audit. No model weights or GPU are needed. For a fresh
kernel replay, run `nix develop --command make replay`.

## Run the test suite

On the reference platform (Linux x86-64 with AVX-512), enter the development
shell and check the toolchain before running the suite.

```sh
nix develop
make doctor
make check
```

The suite includes native CPU execution, software Vulkan and compiler tests.
Physical GPU checks are separate. On ARM64, `make cpu` and `make cpu-all`
also work with Clang and GNU Make. Cross-assembly alone tests no hardware.

Run the commands below inside the shell. Pick the study you want to reproduce.
Some sweeps enumerate billions of inputs. See the linked study for hardware
requirements and scope. Use a quiet host for timing.

## Conversion and machine code

Follow the [BF16 example](bf16.md) through the [x86 proof](x86.md).

| Check | Command |
| --- | --- |
| Scalar bytes and register effects | `make x86-text` / `make scalar-isa` |
| All scalar inputs | `make cpu-all` |
| Packed bytes and instruction behavior | `make row-text packed-isa` |
| Packed conversion and fast paths | `make packed packed-all` |
| Compiler lowering | `make lowering` |
| Object and shader hashes | `make artifacts` |
| Linked instruction bytes and archived Zen 5 outputs, no AVX-512 execution | `make x86-isa-record` |
| Instruction model against hardware | `make x86-isa` |
| Cross-assembly and compiler output | `make multiarch-text multiarch-codegen df-rsqrt-text arm64-sdot-text riscv-rvv-text` |
| Replay recorded benchmark evidence | `make evidence` |
| Earlier [image quantization experiment](evidence.md) | `make exhaustive` |

## GPU execution

For [Vulkan](gpu.md), software checks use lavapipe. AMD hardware checks use RADV. See the [accelerator notes](accelerators.md) for actual device runs.

| Check | Command |
| --- | --- |
| Software Vulkan | `make gpu-soft` |
| Hardware Vulkan | `make gpu` |
| AMD execution and disassembly | `make gpu-amd` / `make gpu-isa` |
| Shader interpreter and proof | `make shader-check` |
| Pipeline capture and exhaustive runs | `make gpu-capture` / `make gpu-all` |
| Offline GPU evidence | `make gpu-evidence` |
| Distance comparisons | `make gpu-hypot-soft` / `make gpu-hypot-bench` / `make gpu-hypot-isa` |
| Cube root with software controls, hardware nonfinite or hardware full domain | `make gpu-cbrt-soft` / `make gpu-cbrt-special` / `make gpu-cbrt-all` |
| Vulkan batch controls and host comparisons | `make gpu-model-controls gpu-llm-soft gpu-transformer-soft gpu-quantdot-soft` / `make gpu-llm gpu-transformer gpu-quantdot` |
| Exponential and logarithmic comparisons | `make gpu-explog-soft` / `make gpu-explog-bench` |
| Local PTX, TPU dry run and notebook checks | `make cuda-ptx-check tpu-dryrun colab-check` |

## Arithmetic and compiler passes

See [square roots](root.md), [quotients](divide.md), [FMA rounding](odd.md) and [math functions](math-core-cr.md).

| Check | Command |
| --- | --- |
| Build the plugin and check square root comparisons | `make plugin root-ir root-proof` |
| Native square root boundaries | `make root-native root-edges root-all` |
| Comparison chains | `make chain-ir chain-proof` |
| Native chains | `make chain-native` |
| Quotient comparisons | `make divide-proof divide-isa divide-native` |
| Wider thresholds | `make promote-isa promote-all` |
| Signed differences | `make difference-isa difference-all` |
| Native difference filters | `make difference-native` |
| Quotient benchmarks | `make bench-quotient` |
| Half precision and BF16 rounding | `make odd-proof odd-shapes odd-native odd-isa` |
| Rounding benchmarks | `make bench-odd` |
| Count BF16 errors | `make bfone-census bfone-census-ubsan` |
| Sweep intermediate precision | `make bfone-precision` |
| Single FMA lowering | `make bfone-replay bfone-shapes bfone-native bfone-ubsan bfone-isa` |
| FMA benchmarks | `make bench-bfone` |
| BF16 packing | `make bfloat-pack` |
| BF16 loads | `make bfloat-load` |
| Fused operations and rounding | `make fused-isa` |
| [Rounded square root and reciprocal](staged-root.md) | `make staged-grid` for the integer check, `make staged-root staged-full` on AVX-512F and `python3 -BO benchmarks/staged_evidence.py` for timing replay |
| [Direct inverse-root contract](rsqrt-cr.md), scalar driver, old midpoint split and independent integer and MPFR checks | `make rsqrt-cr-scalar rsqrt-split direct-correction direct-mpfr` |
| Discovery fixtures and reduced AVX-512 driver | `make test-discover rsqrt-cr` |
| All input words in contiguous 65,536-word blocks on the scalar and AVX-512 paths | `make rsqrt-cr-full` |
| Math functions and reciprocal square root lowering | `make math-core-cr math-core-avx512 rsqrt-ir rsqrt-native century-ir century-native` |
| Vulkan batch controls and host comparisons | `make gpu-model-controls gpu-llm-soft gpu-transformer-soft gpu-quantdot-soft` / `make gpu-llm gpu-transformer gpu-quantdot` |
| Exponential and logarithmic comparisons | `make explog-ir explog-native` / `make bench-explog` |
| Distance kernels and bytes | `make hypot hypot-text` |
| Distance lowering | `make hypot-ir hypot-native` |
| Spatial benchmarks | `make bench-hypot` |
| Cube root inputs | `make cbrt cbrt-all` |
| Cube root lowering | `make cbrt-ir cbrt-native` |
| Cube root benchmarks | `make bench-cbrt` |

### Reciprocal of a rounded square root

For the [staged study](staged-root.md), run the integer check on any
supported host. The hardware and compiler examples target z. Inspect
the `build/up-*.o.dis` files. The full tests compare every input word.
Timing replay works without the measured CPU.

```sh
make staged-grid
make staged-root staged-full llvm-lowering up-inverse-ir up-inverse-native up-inverse-full
make lift-root lift-full
make bench-staged bench-inverse bench-late bench-lift
python3 -BO benchmarks/staged_evidence.py
```

Follow the [plans](../benchmarks/staged-plan.md) on a quiet host with a
clean revision. Use a new output directory for each session. For the
first two trials omit `--late` or replace it with `--inverse`,
respectively. Use `--lift` for the fourth trial. Use the recorded revision to reproduce a particular
build. The timer and native objects evolved between experiments.

```sh
python3 -B benchmarks/staged.py --late --cpu 14 --out build/late-run
python3 -BO benchmarks/record.py build/late-run --save build/late-run.tar.gz
```

### Direct reciprocal square root

The [single-rounding study](direct-root.md) distinguishes portable
arithmetic checks, compiled x86 sweeps and archived GPU execution.
In the pinned shell, run the following without a GPU.

```sh
make direct-seeds direct-midpoint-scan direct-oracle direct-mpfr
make force-sample
python3 -BO benchmarks/direct.py --current
python3 -BO benchmarks/force_cuda.py --current
python3 -BO benchmarks/force_cuda.py --exact
make force-full
make replay proof-coverage
```

The force sample compares 16 triples per seed and size. The
`--exact` check recomputes those triples with integer arithmetic.
`force-full` compares complete CPU input and output digests and
takes longer. Each `--current` also checks source identities, trial
coverage, the saved listing and the device transcript. None of
these commands executes CUDA. Use `make direct8 direct16 direct-full
wide-root-text wide-root-full` on z for AVX2/FMA, AVX-512 and the
serial and parallel eight-lane widening leaves. The full sweeps test contiguous words.
For the second compiler use `gcc` in place of `clang` on the
`make -Bn direct8 direct16` compile lines with separate output names,
then run each with and without `--full`.

### Direct x86 trials

Run `make unscaled8 unscaled16 direct-oracle` for the input and
estimate controls on z, then `make unscaled-full`. The second
compiler uses `gcc` on the same compile lines with
`-Wno-unknown-pragmas`. Keep separate output names and run both
sizes with `--full`. The mathematical experiment and the performance
tests have [different scopes](direct-root.md#skip-exponent-reduction-on-x86).

Run `make bench-direct` for output comparisons. To include the external
[CORE-MATH scalar source](https://gitlab.inria.fr/core-math/core-math/-/blob/df4d068f2408344133a0963b08b80ef6b0752fd2/src/binary32/rsqrt/rsqrtf.c),
set `CORE_RSQRT` to its local path. The build checks the pinned digest.
The [four-layout protocol](../benchmarks/direct-x86-plan.md) used
revision `c8c93b07`, x86-64-v3 and v4, and CPU 14 of the 32-thread z
host. On a quiet host with matching topology use new empty output
locations. Stop on any failure.

```sh
set -e
make -B bench-direct CORE_RSQRT="$CORE_RSQRT"
for layout in dx16-core dx16-core-alt dx8-core dx8-core-alt
do
    python3 -uBO benchmarks/direct_x86.py --core --cpu 14 --layout "$layout" --out "build/$layout-trial"
done
```

Replay the retained observations offline with
`python3 -BO benchmarks/direct_x86_evidence.py --show`. Use `--full`
to also regenerate all streaming words. Both modes reconstruct the
particle, normalization, feedback and smaller map fixtures.

For the [AVX2 follow-up](direct-root.md#avoid-subnormal-arithmetic-on-avx2),
use `make converted8 subtracted8 direct-oracle direct-lifts-full`.
Apply the GCC procedure above to each new compile line. To reproduce
the timings on the same host at `0017692c`, with the same checks, run

```sh
set -e
make -B bench-direct-lifts
for layout in dx-lifts dx-lifts-alt
do
    python3 -uBO benchmarks/direct_x86.py --lifts --cpu 14 --layout "$layout" --out "build/$layout-trial"
done
```

The same offline reader covers both studies.

### Accelerator usage

A fresh accelerator experiment incurs usage. Follow the private
runtime and budget instructions in [the accelerator section](#accelerator-records)
and prepare locally first. Use Bash and choose `direct` or `force`.
Each experiment has its own small request file. It anchors the
directory used by `colab download`. Do not rely on the current
working directory inside the runtime.

```bash
set -eu
umask 077
part=force
d=$(mktemp -d "build/$part.XXXXXXXX")
s="asif-$(basename "$d" | tr . -)"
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
colab sessions
colab usage
python3 -BO tests/colab/transfer.py assemble "$d" "$d/t4.txt" --part "$part"
reader=benchmarks/direct.py
if [[ $part == force ]]; then reader=benchmarks/force_cuda.py; fi
python3 -BO "$reader" --capture "$d"
```

The readers require the same device identity, compiler and supported
instruction patterns. A difference requires inspection. The transfer
and arithmetic checks cannot authenticate where a new log came from.

## Detection and audio

The optional [detector](nms.md) and [audio](rms.md) experiments fetch external assets. Review their input requirements first.

| Check | Command |
| --- | --- |
| Intersection over union | `make iou-isa iou-all` |
| Fetch and capture detector inputs | `make detector-fetch` then `make detector-capture nms-original` |
| Suppression and detector outputs | `make nms-check detector-check` |
| Detection benchmarks | `make bench-nms` |
| Audio thresholds | `make rms-isa rms-all` |
| Fetch and build audio fixtures | `make ffmpeg-build speech-fetch` then `make -j2 ffmpeg-check` |

## Batched inference

Start with [llama.cpp setup](llama.md) for experiments that need the external library and BF16 model. The first row downloads these inputs.

| Check | Command |
| --- | --- |
| Prepare llama.cpp and BF16 inputs | `make llama-build smol-fetch` then `make ggml-rows smol-check` |
| Batching and arithmetic order | `make matrix-check` |
| Panel traversal | `make panel-isa` |
| Graph and reduction order | `make matrix-ubsan matrix-sweep` |
| Matrix benchmarks | `make bench-matrix` |
| Tile benchmarks | `make bench-tiles` |
| Greedy decoding | `make bench-greedy` |
| Retained cache state | `make retained-check retained-sanitize retained-swaps` |
| Rejected guesses | `make rejected rejected-sanitize rejected-isa rejected-sweep` |
| Dot product tiles | `make dot-isa tile-isa dot dot-text` |
| Fixed layouts | `make fixed fixed-isa fixed-ubsan fixed-replay` |
| Fixed tiles against ggml | `make fixed-library` |
| Reference dot product | `make ggml-dot` |
| Loaded library instructions | `make library-isa` |
| Wide merge elimination | `make merge-all` |
| Final score proofs and bindings | `make readout-isa readout-bindings readout-certs` |
| Final score tests | `make readout-check readout-team readout-sanitize` |

## Transformer experiments

The [SmolLM2 demo](smol-4silicon.md) expects `.local/refs/smol-q4_0.gguf`. Follow the [Q4 preparation steps](../VERIFICATION.md#optional-model-reproduction) after the BF16 download. Check for skipped model tests in the sampling and paged attention output.

| Check | Command |
| --- | --- |
| Activation lowering | `make actgate-ir actgate-native` |
| RMS normalization | `make llm-rmsnorm rmsnorm-text` / `make gpu-rmsnorm-soft gpu-rmsnorm` |
| Layer and group normalization | `make llm-layernorm layernorm-text` |
| Quantized dot products | `make llm-quantdot quantdot-text` / `make gpu-quantdot-soft gpu-quantdot` |
| Transformer block | `make llm-transformer` / `make gpu-transformer-soft gpu-transformer` |
| Autoregressive decoding | `make llm-autoreg` / `make gpu-autoreg-soft gpu-autoreg` |
| SmolLM2 on CPU and Vulkan | `make llm-smol` / `make gpu-smol` |
| Sampling | `make llm-sampling` |
| [Runtime page lookup](inference-audit.md#page-selection-after-loop-vectorization) and cross-compilation | `make page-order attention-isa` on x86-64, `make page-order` on Arm |
| Paged attention | `make llm-paged-attn llm-smol-serve` |
| Low precision, routing and training | `make llm-frontiers sci-linalg` |

### Q4 column projections

For the [column study](q4-columns.md), `make q4-limits` runs the
quantizer boundary cases on a baseline CPU. On z with AVX-512 VNNI,
`make q4-columns` adds the forced vector faults and packing, dispatch
and slice checks. No weights are needed for either or for the archived
timing reader.

```sh
python3 -BO benchmarks/columns_evidence.py --show
make smol-columns
make bench-columns
```

The last two commands need the pinned local Q4_0 file. They check
complete traces, count separate and fused updates and reconstruct the
timing fixtures. For [new measurements](../benchmarks/columns-plan.md),
use a quiet z with a clean working change and fresh output paths.
The recorded study ran at `3e281acd`. These commands run the current
sources. The accounting checks assume CPU 14 on this host.

```sh
for mode in main reverse; do
  dir=".local/columns-$mode"
  taskset -c 14 python3 -BOu benchmarks/columns.py --cpu 14 --link "$mode" --out "$dir" || exit 1
  python3 -BO benchmarks/record.py "$dir" --save "$dir.tar.gz" || exit 1
done
```

## Independent math reference

Run `make oracle-trace` in the default shell for [the midpoint
controls](math-audit.md#a-resolved-word-hidden-by-a-diagnostic).
This builds two scalar references with FLINT and no FMA ISA requirement.
At `466f3c73` on x86-64 with FMA, build the original with
`nix develop .#oracle --command make build/oracle` and run
`python3 -BO tests/oracle/trace_midpoints.py build/oracle --expect-gap`.

For historical scalar sweeps on x86-64 with FMA, use the named shell.

```sh
nix develop .#oracle --command make oracle-tables oracle-orders oracle-cases
nix develop .#oracle --command make oracle-tails
./build/oracle j1f 00000003
python3 tests/oracle/cases.py --samples 8192 | ./build/oracle
```

For the historical sampled failure, use revision `7804b6f1`,
before the numerical fixes. The candidate header there is byte-identical
to the inherited one. `oracle-cases` is expected to fail on that revision.

To split an input interval, give hexadecimal endpoints, exclusive at the
right. Omitting both endpoints requests all 2³² words for one function.
Repeat the same command to resume. The following small example checks
32,768 inputs in four shards.

```sh
python3 -B tests/oracle/sweep.py softplusf .local/coverage --begin 39ea0000 --end 39ea8000 --bits 13
python3 -B tests/oracle/sweep.py softplusf .local/coverage --begin 39ea0000 --end 39ea8000 --bits 13 --verify
```

The verifier reconstructs every required range and checks its count,
command, executable SHA-256 and summary digest. Missing or invalid records
fail verification. Failed and unresolved shards get no completion record.
Use a fresh directory for a different executable. The checks assume honest
records and a stable environment. They cannot authenticate execution.

For the historical tail failures use revision `58b7816c`. To export
expected words and check AVX-512 on an x86-64-v4 machine, run

```sh
nix develop .#oracle --command make build/oracle.vectors oracle-avx512
sha256sum build/oracle.vectors
```

On Apple silicon use the same source revision and `build/oracle.vectors`,
verify its SHA-256, then run the following from the checkout root.

```sh
shasum -a 256 build/oracle.vectors
sh tests/oracle/check-apple.sh
clang -std=c11 -O2 -fno-fast-math -ffp-contract=off -fno-lto \
  tests/oracle/candidate.c tests/oracle/tails.c -o build/apple-tails
./build/apple-tails
```

### Fixed math regressions

Use `make oracle-scalar-regression` on a baseline CPU. On z run
`make oracle-regression` for the scalar and AVX-512 drivers. Run
`nix develop .#oracle --command make oracle-recheck` to recalculate
the expected values from the independent reference. The
[coverage check](math-audit.md#which-failures-the-regression-job-actually-exercises)
also requires the named historical inputs and answers.

For Apple silicon generate the following input at the same revision
and verify its SHA-256 after transfer.

```sh
mkdir -p build
python3 -BO tests/oracle/regression.py --emit >build/regression-panels.vectors
shasum -a 256 build/regression-panels.vectors
# bff5aeb50d6a33d34fe0ae866227cda865541c5b626796dc2327909cad5a7805
sh tests/oracle/check-apple.sh build/regression-panels.vectors
sh tests/oracle/check-apple.sh tests/oracle/regression.vectors
```

Require 99,264 and 188 checked values respectively and zero wrong
and signaling counts in each of the scalar, NEON and Metal runs.

## Binary32 exponential

[Study and contracts](vector-exp.md) · [Timing plan](../benchmarks/exp-plan.md)

The first line replays the rational certificates and the archive
without AVX. The second needs AVX2, FMA, AVX-512F and VL. It injects
faults in a temporary copy of the kernels.

```sh
make expf-design expf-ledger
make expf-panel
```

For fresh x86 results, use the pinned Linux build with glibc 2.44-57.
Expect about 2.1 GiB of raw MPFR tiles. Increase `--jobs` only within
the host budget. The scalar differential needs two simultaneous
processes. The collector also builds a mixed-lane census of all
words and checks all contraction masks. Do not run the sweep during
a timing session.

```sh
make -j2 expf-binaries build/expf-oracle
python3 -BO tests/kernels/expf/generate.py --jobs 2
python3 -BO tests/kernels/expf/collect.py build/expf-run --jobs 2
python3 -BO tests/kernels/expf/ledger.py --stage build/expf-run --output build/expf-review.gz
python3 -BO tests/kernels/expf/ledger.py --objects
```

Both generation and collection accept `--resume` with the same paths.
Keep failed intervals and their exact diagnostics. Use a fresh
directory after changing sources or compilers. Staging a comparison
rechecks counts, source identities, lane sums, error witnesses,
pinned glibc selections and both compiler reports. A stage does not
replace the reviewed ledger. Compression and filesystem paths can
vary. Compare decompressed content and environment metadata before
interpreting a difference.

Replay measured pairs and print block statistics without a model.

```sh
python3 -BO benchmarks/exp_evidence.py --show
```

To rebuild the timed objects use `CORE` pointing to
`src/binary32/exp/expf.c` in CORE-MATH revision
`df4d068f2408344133a0963b08b80ef6b0752fd2`. The driver checks its
SHA-256 and compiles that file locally. No separate CORE-MATH build
is needed. `CAPTURE` names the private Inkling CPU capture directory
containing `plain-d0.f32` and `plain-d1.f32`. The last command checks
all arrays against the retained input and output identities.

```sh
python3 -BO benchmarks/exp_build.py --core "$CORE" --check build/expf-native --jobs 2
python3 -BO benchmarks/exp_evidence.py --objects --full "$CAPTURE"
```

Fresh timings require a clean checkout and a quiet 9950X with the
recorded topology and CPU 14 available. Run each layout once per
session, serially. The recorded run used the default fixture path.
`--show` gives bootstrap endpoints, exact median rank interval endpoints
and loss and tie counts for each configuration. Archive replay leaves
the hardware experiment separate.

```sh
for name in xp-clang xp-clang-alt xp-gcc xp-gcc-alt
do
  python3 -BOu benchmarks/exp_trial.py --fixture "$CAPTURE" --layout "$name" --out "build/trial-$name"
  python3 -BO benchmarks/record.py "build/trial-$name" --show
done
```

## Attention arithmetic

Run `make scale-down` for the small scaling and attention regressions and
`make scale-down-classes` for the full [significand test](attention-boundary.md).

### Full binary32 sweeps

Use an immutable copy across a long run, so later test builds cannot
replace a running program. The directory for records and the ledger
output below are separate. Choose the process count to fit the host.

```sh
nix develop .#oracle --command make build/oracle
run=$(mktemp -d build/softplus.XXXXXXXX)
cp build/oracle "$run/oracle"
python3 -B tests/oracle/sweep.py softplusf "$run/records" \
  --binary "$run/oracle" --bits 23 --jobs 14 --archive "$run/softplusf.gz"
python3 -B tests/oracle/sweep.py softplusf "$run/records" \
  --binary "$run/oracle" --bits 23 --verify
python3 -B tests/oracle/sweep.py softplusf "$run/softplusf.gz" --bits 23 --verify
```

The second command using the directory compares records to the local
binary. The final command checks the ledger independently of any local
build. It reconstructs all ranges and validates the binary identity
*within* the records, without executing commands from the archive.
Add `--binary "$run/oracle"` to the last command to require the same
executable SHA-256. To resume an interrupted computation, reuse the same
path and binary. The command and path enter the ledger. Existing ledger
files are never overwritten. `make oracle-coverage` checks damaged records,
the function census and the reviewed index digest. The files alone do
not establish execution provenance or mathematical correctness.

### Loss rounding controls

`make loss-orders` uses MPFR to check the real loss and both serial
orders for the [recorded cases](ordered-loss.md). It also checks the
integer and Decimal reference. Use `python3 -BO benchmarks/rows_loss.py
build/rows-loss --host` to require the same scalar libm results as
on z. Other libm versions can legitimately differ.

Use `make one-plus` for the boundary inversion and short ordered
sums. `make one-plus-full` additionally executes both orders at
every length through 65,536 classes and the long equality witnesses.
The second command exercises billions of individual additions.

### Compare scalar builds

Use z and the pinned x86-64 shell. Start with `make oracle-coverage
oracle-compare-control`. The source check applies the reverse patches
in a temporary directory and compares seven input files at each step.
It needs neither a Git repository nor FMA. The C negative control uses
x86-64 SSE2. Rebuild the actual programs before a new full execution.

```sh
python3 -BO tests/oracle/revisions.py
run=$(mktemp -d build/revisions.XXXXXXXX)
python3 -BO tests/oracle/crosscheck.py "$run/shards" "$run/comparison.gz" --jobs 14
python3 -BO tests/oracle/crosscheck.py "$run/shards" "$run/verified.gz" --verify
```

`python3 -BO tests/oracle/crosscheck.py --archived` checks the
[retained result](../tests/oracle/evidence/revisions/results.gz).
The original run used 14 concurrent processes. Reduce `--jobs` as needed.

For a fresh execution use an empty shards directory. Reuse it to
resume. Each command writes its named archive after checking all
records. Keep the executable paths fixed. The archive includes
the exact command, revision, program digest and output for each
shard. `--verify` reads an existing directory without executing
the compared programs. To regenerate the patches themselves from
a local repository with all revisions use `revisions.py --from-git`.
This rewrites the patch files and requires the recorded base sources.

### LLVM numerical contracts

Run `make math-contracts` for the call eligibility tests and a linked
libm comparison. The controlled math fixtures and benchmark builds
use an [explicit numerical assumption](compiler-audit.md#opt-in-boundary-for-numerical-calls).
Ordinary unmarked libm calls are ineligible by default. The global
flag on these experiments has no independent evidence for an arbitrary
libm or dynamically bound function.

Use `nix develop .#oracle --command make math-preimages` for the native
binary32 predicate experiment. After that build a smaller rerun can use
`python3 -B tests/llvm/adversarial/predicates.py --groups trigamma logit --level O0 O3`.
The generator overwrites its scratch files in `build/preimages`.

On Linux, reproduce [the missing worker](review.md#successful-status-with-no-work)
with a `75a79f76` or `393c50f5` driver and the current fixture.
Use the matching headers for the historical driver. The corrected
driver should exit 1 at the first join. Run `make oracle-thread-errors`
for the automated Linux checks.

```sh
make plugin
driver=tests/llvm/rsqrt_native.c
clang -O1 -fno-math-errno -ffp-contract=off -DBUILD_KERNELS -S -emit-llvm "$driver" -o build/skip.ll
opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract \
    -passes='function(as-if-rsqrt),default<O3>' -verify-each build/skip.ll -o build/skip.bc
clang -O3 -fno-math-errno -ffp-contract=off -pthread "$driver" build/skip.bc \
    tests/llvm/adversarial/skip_workers.c -Wl,--wrap=pthread_create,--wrap=pthread_join \
    -lm -o build/skip
build/skip
```

### Widened binary32 norms

Use `make hypot-widen` on x86-64-v4 Linux to reproduce the
[constructed rounding failures](hypot-audit.md) on the old provisional
block output and check repairs. Run `make hypot-midpoint-full` for the
larger integer reference stream. The smaller `make hypot-midpoint` runs
as part of `make check`. For a standalone replay on Apple Silicon copy
`kernels/hypot_midpoint.h`, `tests/kernels/hypot_midpoint.c` and the
generated `build/hypot-vectors` with those relative paths.

```sh
clang -std=c11 -Wall -Wextra -Werror -O3 -ffp-contract=off -fno-fast-math \
  -fno-lto -mcpu=native tests/kernels/hypot_midpoint.c -lm -o build/hypot-midpoint
./build/hypot-midpoint <build/hypot-vectors
```

Run `nix develop .#oracle --command make hypot-preimages` to test
the LLVM norm comparisons at O0 and O3 with MPFR-bound calls.

## Cross-CPU probes

Follow [the interpretation and limitations](cross-audit.md). From the
root on Linux, use `nix develop .#cross --command bash tests/cross/run-rvv.sh`
for the freestanding RV64GCV tests in QEMU, with no target sysroot.
On AVX-512F x86-64 or AArch64 run `bash tests/cross/native.sh`. Append
`zen5` or `m5` to compare all words to that machine's recording, including
the initial FP control and status word. A different initial environment
or target-specific NaN propagation can change that comparison.

Use `make oracle-filters` to check the scalar, Metal, CUDA and JAX
dictionary data and the generated base-two proof obligations. After
an intentional table change, regenerate with
`python3 -B tests/oracle/certificates.py --write` and run
`make oracle-filters proof`. See [the exact comparison](exp2-rounding.md).

### Local JAX CPU comparison

The [training audit](training-audit.md) used an isolated environment
with CPython 3.14.6 on z. These commands intentionally select the CPU.

```sh
uv venv --no-project --python "$(command -v python3)" .local/jax
uv pip install --only-binary :all: --python .local/jax/bin/python -r tests/training/requirements.txt
JAX_PLATFORMS=cpu taskset -c 14,15 .local/jax/bin/python kernels/tpu/asif_scilin_tpu.py
```

For historical results use the script at `75a79f76` (SHA-256
`266da53ae8288e636939518fe87df2ad2aac4a675b13966f94c83d34dc52de13`).
CPU affinity in this command identifies the original environment.
The timing fields were ignored. The stdlib mode does not invoke JAX.

### Scientific reference replay

In the default shell, `make scientific-cpu scientific-reject` checks
the fixed digests and a deliberate gradient corruption. Both run in
`make check`. For the [full binary32 comparison](training-audit.md#independent-operation-level-replay)
use the MPFR shell. On z the CPU test adds `-mfma` to the project flags.

```sh
nix develop .#oracle --command make scientific-reference
```

For Apple CPU and GPU use the same generated `build/scientific.words`
in an authorized local checkout with a Metal-capable macOS SDK.

```sh
clang -std=c11 -Wall -Wextra -Werror -O3 -fno-fast-math -ffp-contract=off \
  -fno-lto tests/kernels/scilin_det_train.c -lm -o build/scientific-cpu
build/scientific-cpu build/scientific.words
clang -O2 -fobjc-arc -framework Metal -framework Foundation \
  tests/kernels/metal_scilin_det.m -o build/scientific-metal
build/scientific-metal kernels/metal/asif_math_core_cr.metal build/scientific.words
```

### Scaled pairs

For [the subnormal and exponent tests](pair-scaling.md) run
`make scale-df oracle-filters` in the default shell and
`nix develop .#oracle --command make oracle-pairs`. On Apple Silicon,
using the same `build/scale.pairs` file, run the following.

```sh
clang -Ikernels/x86_64 -O2 -std=c11 -fno-fast-math -ffp-contract=off \
  tests/oracle/run_pairs.c -lm -o build/test-pairs
build/test-pairs <build/scale.pairs
clang -O2 -Wall -Wextra -Werror -fobjc-arc -framework Foundation \
  -framework Metal tests/oracle/pairs.m -o build/metal-pairs
build/metal-pairs <build/scale.pairs
```

For the [TwoSum byte and memory results](addition-errors.md#from-input-bits-to-stored-words)
build and check the corresponding functions from the default shell on z.

```sh
make eft-twosum-text build/eft_twosum_neon-aarch64.o build/eft_twosum_rvv-riscv64.o
python3 tools/check_text.py AsIf.AArch64.EFT2SumNEON.bytes as_if_eft_twosum_neon_loop build/eft_twosum_neon-aarch64.o
python3 tools/check_text.py AsIf.RISCV.EFT2SumRVV.bytes as_if_eft_twosum_rvv_step build/eft_twosum_rvv-riscv64.o
```

Both [cross-CPU scripts](#cross-cpu-probes) also run the full exceptional
family and print its size in hex for each operand order.

For the [magnitude-ordered addition](addition-errors.md#a-shorter-avx-512dq-alternative)
check on z, run `make eft-twosum-abs-text`. This requires AVX-512DQ.
It also runs in `make check`. The two printed counts of `007ffffe`
are in hexadecimal and refer to the same family in reversed input orders.

Both cross-CPU scripts also check [underflow in TwoProd](product-errors.md).
The last line of `tests/cross/twoprod.words` gives hexadecimal counts of
finite products, inexact residuals, and inexact residuals with a normal
rounded product. To isolate the inherited x86 leaf, use these commands
in a checkout with the test and the baseline revision.

```sh
mkdir -p build/cross
jj file show -r 75a79f76 kernels/x86_64/eft_twoprod.S >build/cross/inherited-prod.S
clang -O2 -Wall -Wextra -Werror -ffp-contract=off tests/cross/twoprod.c build/cross/inherited-prod.S -o build/cross/product
build/cross/product | diff -u tests/cross/twoprod.words -
```

For [TwoProd's modeled output](product-errors.md#stored-words-and-model-limits)
compare the freshly assembled symbols and, on z, the linked function.

```sh
make eft-twoprod-text build/eft_twoprod_neon-aarch64.o build/eft_twoprod_rvv-riscv64.o
python3 tools/check_text.py AsIf.AArch64.EFT2ProdNEON.bytes as_if_eft_twoprod_neon_loop build/eft_twoprod_neon-aarch64.o
python3 tools/check_text.py AsIf.RISCV.EFT2ProdRVV.bytes as_if_eft_twoprod_rvv_step build/eft_twoprod_rvv-riscv64.o
```

### JAX word audit

In the [JAX environment](#local-jax-cpu-comparison), run the following on z.
`cross-reference` checks the integer oracle independently of JAX.

```sh
nix develop .#oracle --command make cross-reference build/oracle.vectors build/scientific.words
PYTHON=.local/jax/bin/python JAX_PLATFORMS=cpu OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 \
    taskset -c 14,15 bash tests/training/check-jax.sh
```

This checks eager and JIT operations, both full scientific workloads
against MPFR, and rejection of a one-bit mutation. The final
`ValueError: P[64]` line is expected. See `build/scientific-split.json`
and `build/scientific-integer.json` for the positive comparisons.

To reproduce the [inherited failures](jax-audit.md), use the version
of the exposure harness from `e0651ddd`. The only arithmetic changes
through that revision in this script were the two exp2 hard pairs.
The command below removes them and the test should fail.

```sh
jj file show -r e0651ddd kernels/tpu/asif_scilin_tpu.py |
    sed '/(0x3B429D37,/d; /(0xBCF3A937,/d' >build/inherited_jax.py
jj file show -r e0651ddd tests/cross/jax_words.py >build/probe.py
JAX_PLATFORMS=cpu PYTHONPATH=tests/cross taskset -c 14,15 .local/jax/bin/python -B build/probe.py --module build/inherited_jax.py
```

### Accelerator scaling

Run from the checkout root. The [scaling audit](attention-boundary.md#accelerator-scaling-audit)
uses the following targets. The first checks host builds of CUDA
sources, the next two select RADV and llvmpipe explicitly. The JAX
environment is the [local CPU environment](#local-jax-cpu-comparison).
Use `31033766` for the original failures.

```sh
make scale-cuda-host
make scale-vulkan
make scale-vulkan-soft
make build/scale-reference
JAX_PLATFORMS=cpu OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 \
    taskset -c 14,15 .local/jax/bin/python -B tests/cross/scale_jax.py
```

On Apple silicon use the same two Metal files and test sources.

```sh
mkdir -p build
clang -O2 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -fobjc-arc \
    -framework Foundation -framework Metal tests/cross/scale_metal.m -o build/metal-scale
build/metal-scale
```

### Small-angle sine

`make proof` checks the [series and integer rounding results](tiny-sinpi.md)
and audits dependencies. With the [JAX environment](#local-jax-cpu-comparison)
the optional CPU check streams results in increasing magnitude order
and includes the first excluded input. On z use the following.

```sh
make build/tiny-sine
JAX_PLATFORMS=cpu OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 \
    taskset -c 14,15 .local/jax/bin/python -B tests/cross/jax_tiny.py
```

### Inference words

Use the [JAX environment](#local-jax-cpu-comparison) and pinned Q4_0 model
above for the [inference audit](inference-audit.md). These commands
exercise CPU XLA on z. Replace the CPU list if necessary.

```sh
make build/smol-words
python3 -B tests/inference/replay.py --write build/smol.words
jax_cpu() {
    JAX_PLATFORMS=cpu OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 \
        XLA_FLAGS="--xla_cpu_enable_fast_math=false ${XLA_DUMP:-}" \
        taskset -c 14,15 .local/jax/bin/python -Bu "$@"
}
jax_cpu -O tests/inference/quantize.py
jj file show -r 75a79f76 kernels/tpu/asif_tpu_v6e.py >build/inherited-v6e.py
jj file show -r 75a79f76 kernels/tpu/asif_smol_tpu.py >build/inherited-smol.py
XLA_DUMP="--xla_dump_to=$PWD/build/q4-xla" jax_cpu tests/cross/q4_jax.py \
    --source build/inherited-v6e.py --explore
llvm-objdump -d --no-show-raw-insn build/q4-xla/*projection_suite*.o
jax_cpu build/inherited-v6e.py --json build/suite.json
jax_cpu -O build/inherited-v6e.py --json build/suite-noassert.json
python3 -B tests/inference/inherited.py --mode baseline
jax_cpu build/instrumented-smol.py --gguf .local/refs/smol-q4_0.gguf --json build/old.json
python3 -B tests/inference/replay.py --compare build/inherited-{seq,bat}.words
```

Run each command individually. The inherited projection, suite without
`-O`, instrumented baseline and final comparison are expected to fail
on the recorded CPU configuration. In a Git clone, `git show
75a79f76:path/to/file` can supply the same sources. Repeat the last
three commands with `--mode linear`, `rotate`, `both`, `post` or `all`
to isolate the barrier interventions. The last variant should pass.
The full traces remain in ignored `build/`.

For the repaired scripts, C reference and mutation test, after preparing
both model files, run

```sh
make build/smol-words
PYTHON=$PWD/.local/jax/bin/python taskset -c 14,15 sh tests/inference/check-jax.sh
```

### Accelerator records

Run `make -j1 scale-sources scale-cuda-host` for the generated science
kernels, dependency mutations and host check. After a reviewed change
to an embedded header run `python3 -B tools/gen_cuda_math_sci.py`,
inspect the generated diff and rerun the checks.

```sh
jj file show -r 75a79f76 docs/accelerators.md
jj file show -r 75a79f76 kernels/cuda/asif_h100.cu | sed -n '195,210p;592,607p'
make cuda-ptx-check tpu-dryrun colab-check lint
```

[Evidence limits](accelerators.md) apply even when the checks pass.
After changing embedded sources, use `python3 -B tools/gen_colab_notebooks.py`
to regenerate the templates locally.

For the [root predicates](accelerators.md#replacement-root-checks), use
`make root-probe` for the host smoke test and
`nix develop .#oracle --command make root-mpfr` for the independent
reference and neighboring-result mutations. Both executables also
accept two hexadecimal range bounds, for example
`build/root-probe 7f7fffff 80000001`. The upper bound is exclusive.

### Physical model traces

After [input preparation](#inference-words), run `make inference-vulkan`
on z and `LP_NUM_THREADS=2 make inference-soft` for the software control.
They compare all recorded words with the C driver. A successful
invocation replaces `build/inference-vulkan.words` or
`build/inference-soft.words`. A failure can leave an earlier success
on disk. Check the command status. Run `make smol-device-controls`
with these weights to test missing stores on llvmpipe. The portable
`make smol-trace-controls` uses synthetic traces and needs no weights.
See the [false passes](inference-audit.md#when-a-fresh-trace-was-missing).

With the same pinned Q4_0 weights on Apple silicon, from the checkout root use

```sh
mkdir -p build
clang -std=c11 -O3 -mcpu=native -Wall -Wextra -Werror -fno-fast-math \
    -ffp-contract=off -fno-lto -pthread tests/inference/trace.c -lm -o build/smol-words
clang -O3 -mcpu=native -Wall -Wextra -Werror -fno-fast-math -ffp-contract=off \
    -fno-lto -fobjc-arc -framework Foundation -framework Metal \
    tests/kernels/metal_llm_smol.m -o build/metal-smol
build/metal-smol .local/refs/smol-q4_0.gguf kernels/metal/asif_transformer.metal \
    --trace build/metal.words
python3 -B tests/inference/replay.py --write build/arm.words --compare build/metal.words
```

For a direct cross-host comparison, supply the copied `arm.words` and
`metal.words` as arguments to `--compare` on z. Use Python 3.11 or newer.
Read [what ran on each device](inference-audit.md#physical-replay-of-the-fixed-prompt).

### Prompt and schedule comparison

On z with the pinned Q4_0 file, run these from the checkout root.

```sh
make smol-alias build/smol-words inference-vulkan
python3 -B tests/inference/schedules.py --threads 2 --save build/serial >build/schedules.jsonl
cmp tests/inference/schedules.jsonl build/schedules.jsonl
VK_DRIVER_FILES="$AS_IF_ICD_DIR/radeon_icd.x86_64.json" \
    python3 -B tests/inference/device.py build/test-vulkan-llm-smol --token 9384
for padding in 0 17; do
    VK_DRIVER_FILES="$AS_IF_ICD_DIR/radeon_icd.x86_64.json" \
        python3 -B tests/inference/device.py build/test-vulkan-llm-smol \
        --padding "$padding" --control build/serial
done
```

Use `lvp` in place of `radeon` and pass `--software` to `device.py`
to test software Vulkan. Direct driver invocations expect `--software`
as the last argument. For Metal use
the [native build commands](#physical-model-traces), `--threads 8` in
the schedule driver, and pass `build/metal-smol --metal
kernels/metal/asif_transformer.metal` in place of
`build/test-vulkan-llm-smol` to the Python driver. To compare directly
against another CPU run add `--compare DIR` to `schedules.py` with
its saved directory. GPU prompts use sequential prefill only.

For a compiler control on z, after `make build/smol-words`, run

```sh
env -u NIX_ENFORCE_NO_NATIVE clang -std=c11 -O3 -march=native \
    -fno-fast-math -ffp-contract=off -fno-lto -pthread tests/inference/trace.c \
    build/rmsnorm-x86_64.o -lm -o build/smol-alternate
python3 -B tests/inference/schedules.py --threads 3 --binary build/smol-alternate \
    --compare build/serial
```

Use `gcc` or `-march=x86-64-v3` for the non-LTO variants, and
`-ffp-contract=fast` to reproduce the failed contract test. For Clang
full LTO replace `-fno-lto` with `-flto --ld-path="$(command -v ld.lld)"`
using the LLD 23 binary from the `cross` shell. See the
[comparison limits](inference-audit.md#prompts-continuations-and-compiler-settings).

### Sparse RMSNorm

The comparison below needs no weights. On the AMD host the inherited
shader fails the integer reference. Use the current host harness to
keep synchronization, buffer sentinels and validation fixed.

```sh
make build/test-vulkan-llm-rmsnorm
git show 75a79f767b7779d53a85dfc01bfbd352a951f669:kernels/vulkan/llm_rmsnorm_32.spvasm >build/old-rms.spvasm
spirv-as --target-env vulkan1.1 build/old-rms.spvasm -o build/old-rms.spv
spirv-val --target-env vulkan1.1 build/old-rms.spv
VK_DRIVER_FILES="$AS_IF_ICD_DIR/radeon_icd.x86_64.json" python3 -B tests/cross/rms_rows.py build/test-vulkan-llm-rmsnorm build/old-rms.spv
```

On z, SPIRV-Tools v2026.4, the original binary hashes to
`ebca6bc4c94808d5f8ab40b21b4479f049c9e6c6032287fa42127557dc119bbd`.
Capture the compilation locally by setting `RADV_DEBUG=shaders` and
`MESA_SHADER_CACHE_DISABLE=true` for that command and redirecting
stderr to a file. To run the software control select
`lvp_icd.x86_64.json` and append `--soft`. On macOS run

```sh
mkdir -p build
clang -fobjc-arc -O3 -fno-fast-math -ffp-contract=off -framework Foundation -framework Metal tests/kernels/metal_llm.m -o build/test-metal-llm
python3 -B tests/cross/rms_rows.py build/test-metal-llm kernels/metal/asif_llm.metal
```

After producing `build/old-rms.spvasm` above, replay all eight
combinations on the AMD device and compare the current shader on both
devices. The assembler helper expands `; @include rn32.spvinc` and
leaves the standalone SPIR-V assembly at `build/llm_*.spv.s`.

```sh
VK_DRIVER_FILES="$AS_IF_ICD_DIR/radeon_icd.x86_64.json" python3 -B tests/cross/rms_ablation.py
make gpu-rmsnorm gpu-rmsnorm-soft
```

### Vulkan unary words

`make rn32-vulkan rn32-vulkan-soft` checks the isolated square root
and reciprocal helpers on a stratified sample using the pinned C flags
in the Makefile. For the full [RADV check](inference-audit.md#every-input-word-for-the-two-vulkan-helpers)
use Bash on z. Each invocation accepts aligned half-open bounds in
hexadecimal (multiple of `100000`). Resume by checking the missing
ranges with the identical binaries and driver. A failed range
invalidates the aggregate until it has passed in full.

```bash
set -euo pipefail
export VK_DRIVER_FILES="$AS_IF_ICD_DIR/radeon_icd.x86_64.json"
make rn32-vulkan
for op in sqrt reciprocal; do
    exe=build/test-rn32-$op
    shader=build/rn32-$op.spv
    sha256sum "$exe" "$shader"
    for ((n=0; n<16; n++)); do
        printf -v first '%08x' "$((n<<28))"
        printf -v end '%08x' "$(((n+1)<<28))"
        taskset -c 14 "$exe" "$shader" --words "$first" "$end"
    done
    sha256sum "$exe" "$shader"
done
```

### Strict Vulkan inference

`make llm-spirv-strict` assembles and validates all the KHR variants,
including in `make check`. On the AMD host `make gpu-llm-strict`
executes the synthetic tests and `make inference-strict` compares the
pinned model trace with the serial CPU. To exercise the full grid,
use the same control directory from
[the schedule test](#prompt-and-schedule-comparison) or omit
`--control` to regenerate from `build/smol-words`.

```sh
make gpu-llm-strict inference-strict
for pad in 0 17; do
    AS_IF_VK_STRICT=1 VK_DRIVER_FILES="$AS_IF_ICD_DIR/radeon_icd.x86_64.json" \
        python3 -B tests/inference/device.py build/test-vulkan-llm-smol --padding "$pad"
done
```

### Inherited inference failures

On x86-64 with the pinned Q4_0 model and the original Git object
available, `bash tests/inference/history.sh` extracts a private copy
from `75a79f76` into a temporary build directory. It instruments the
original paged test, repeats with scoring enabled, and injects a one-bit
error into an early row of the CUDA host model. See the [observed
failures](inference-audit.md#two-tests-that-accepted-the-wrong-experiment).

For the [inverse-function midpoint checks](math-audit.md#a-tail-midpoint-in-inverse-erfc)
run `nix develop .#oracle --command make oracle-inverse`. The table
audit also invokes it. The standalone check reads the current scalar
tables and requires MPFR, with no Arb inverse or kernel execution.

### Offline and private accelerator pilots

`make cuda-pilot-record` recompiles the separate integer census,
checks its agreement with the [retained T4 record](accelerators.md#physical-t4-pilot),
then runs corruption tests. No allocation is needed.
From the repository root prepare only the explicitly listed sources.

```sh
mkdir -p build
python3 -B tests/colab/bundle.py pilot >build/cuda-pilot.py
python3 -B build/cuda-pilot.py host
python3 -B tests/colab/bundle.py jax >build/jax-pilot.py
jax_cpu build/jax-pilot.py cpu
```

For an optional private replay with an authenticated Colab CLI and
authorized compute, check `colab usage` before and after. The following
commands each request a fresh runtime and release it on exit. Capture
stderr privately, keep it separate from the stdout records, and verify
release with `colab sessions`. On z supply the existing CA bundle for
the WebSocket client through `WEBSOCKET_CLIENT_CA_BUNDLE=/etc/ssl/certs/ca-bundle.crt`
and `SSL_CERT_FILE=/etc/ssl/certs/ca-bundle.crt` in the command environment.
This preserves certificate verification.

```sh
colab run --gpu T4 --timeout 155 build/cuda-pilot.py >build/t4.txt
python3 -B tests/colab/evidence.py build/t4.txt
colab run --tpu V5E1 --timeout 150 build/jax-pilot.py >build/v5e.txt
```

The CUDA pilot at `68bde2d5` and JAX pilot at `539c0a81` are frozen
examples. The historical source hashes and tool versions are part of
each record. Rebuilding from a later checkout can change either.
For JAX on NVIDIA, pass `gpu` after the script name. The JAX script
requires the requested backend and checks result placement.

### Rotary key intervention

With the [pinned GGUF](inference-audit.md#weights), run
`make smol-intervention` for the explicit, single-component intervention.
`make smol-contraction` additionally checks the observed native Zen 5
Clang build and the search up to ID 155. The contracted test is specific
to the observed code generation. [Interpret the controls](inference-audit.md#an-invisible-rotary-key-can-change-a-later-decision)
before using a different build. On the Apple M5 Pro with Apple Clang
21.0.0 and Python 3.15.3 the commands were equivalent to

```sh
mkdir -p build
for pair in trace:words resume:resume intervene:intervene trace:fast intervene:ifast; do
    flag=off
    case "$pair" in *fast) flag=fast;; esac
    clang -std=c11 -O3 -mcpu=native -Wall -Wextra -Werror -fno-fast-math \
        -ffp-contract="$flag" -fno-lto -pthread "tests/inference/${pair%:*}.c" -lm \
        -o "build/smol-${pair#*:}"
done
python3 -BO tests/inference/intervention.py --search --fast m5
```

For the Linux instruction check, append `-gline-tables-only` to the
`build/smol-words` and `build/smol-fast` compile commands (use `make -nB`
to see them), writing to new executables. For each original and debug
executable use `llvm-objcopy --dump-section .text=FILE EXE` with distinct
files, then `cmp` on each pair. Use `llvm-objdump -dl EXE` to inspect
the lines from `asif_rope_apply_table`.

### Inkling 2 Mini

For [CLM-058 through CLM-061](inkling.md), `make inkling-portable`
runs synthetic corruption, arithmetic and recorder checks on CPU.
It cannot establish the physical measurements. The commands below
use an Apple M5 Pro and local, trusted model and library files. No
transcript, weights or generated caches need to leave the machine.
Allow 8 GiB of private scratch space in addition to the model and build.
The verifier uses only the Python standard library (3.11 or newer).

Set `MODEL` to the [pinned GGUF](https://huggingface.co/ggml-org/Inkling-2-Mini-GGUF/tree/0bdc580634ceac4c4d921f452777bf44228de9af)
named `Inkling-2-Mini-NVFP4.gguf`. `record.py` checks the whole-file
SHA-256 and extracts the slot-10 projection. Use `INC` and `LIB` for
the headers and library directory of llama.cpp 1.1.1 build 12977
(`1579b02`) with Metal. In the tested build `LIB` is the `lib` directory
beside the `bin` containing `llama-cli`, with loadable CPU and Metal
backends in `bin`. Check `llama-cli --version` and the actual offload
in each `init.log`. From the repository root, use a **new** output
directory for each run.

```sh
umask 077
f=tests/inference/inkling
root=.local/inkling/replay1
mkdir -p .local/inkling
clang++ -std=c++17 -Wall -Wextra -Werror -O2 -fno-fast-math -ffp-contract=off \
  -isystem "$INC" "$f"/trace.cpp -L"$LIB" -Wl,-rpath,"$LIB" \
  -lllama -lggml -lggml-base -o .local/inkling/trace
python3 -BO "$f"/record.py .local/inkling/trace "$MODEL" "$root"
python3 -BO "$f"/study.py "$root"
```

Each phase retains input tokens, logs, raw arrays and a manifest.
The final command checks complete input and output files against
`study.json`. `--measure` emits an untrusted measurement for comparing
other builds. Never replace the expected receipt automatically.
Startup logs have variable addresses and timings. Their manifest entries
are checked in transport, with offload checked separately from the stable
payload hashes. The initial runs through phase 16 used several driver
versions. The original reader and measurements are available at
`594756cc`. The current driver also records additional route and mask
metadata. The mismatched expert observation at `a48ebd58`
can be reproduced without a GPU with `test_record.py` from `78d24bb1`.

For expert checks, `weights.py --plan` prints the input filenames, inclusive
byte ranges, pinned URLs and SHA-256 values. Put those named byte strings
in a private `SLICES` directory. Alternatively `weights.py --files DIR` can
check the same ranges in the two complete model files. The expert arithmetic
replay and native batch export use the slice directory.

```sh
python3 -BO "$f"/weights.py --plan
python3 -BO "$f"/weights.py --slices "$SLICES"
python3 -BO "$f"/experts.py MTL0 "$root"/ink-metal{18,10,15,06,20}
python3 -BO "$f"/experts.py CPU "$root"/ink-cpu{17,10,15,06,20} \
  --slices "$SLICES" --batch "$root"/q8pilot.batch
```

Use Bash or Zsh for brace expansion. Both projection observers use the
CPU boundary, but each expert observer uses its **own** boundary.
The donor in both cases is the CPU prefix. A change in the preceding
request is tested by the extra observation in phase 20. Treat a changed
input as an invalid comparison.

### Expert dots and byte lookups

For [the rounding-order study](inkling-dot.md) and [the permute
pass](byte-lookup.md), run the following from the pinned Linux shell.
The first group requires no AVX-512 execution. The object inspections
target the pinned x86 toolchain. The proof replay uses the normal
audited imports.

```sh
make -j1 nvfp4-portable nvfp4-scope byte-lookup-llvm nv-byte-objects pin-mir
LEAN_NUM_THREADS=1 make -j1 pin-decoded replay proof-coverage
python3 -BO benchmarks/nv_q8_evidence.py
python3 -BO benchmarks/nv_q8_evidence.py --study byte --show
```

On z with F16C, VNNI, VBMI and the pinned toolchain, add

```sh
make -j1 nvfp4-vnni nvfp4-direct byte-lookup-native nv-byte-native pin-status grid-scale-mx
make -j1 nvfp4-peak-all
```

For physical replay use the batch above and the matching build of
`llama-cli`. Run one CPU library per host. Set `backend=apple` and
`so=libggml-cpu-apple_m4.so` on the Mac, `backend=amd` and
`so=libggml-cpu-zen4.so` on z. Use fresh output filenames. Only use
trusted binaries. The extended position check is a separate test.

```sh
f=tests/inference/inkling
lib="$(dirname "$(realpath "$(command -v llama-cli)")")/$so"
python3 -BO "$f"/ggml_probe.py "$lib" --batch "$root"/q8pilot.batch "$root"/q8pilot."$backend"
python3 -BO "$f"/test_fusion.py --physical "$backend"
python3 -BO "$f"/test_positions.py "$backend" "$lib"
```

Keep both result packets and the original batch together privately.
With all three under `$root`, on z run

```sh
python3 -BO "$f"/test_q8.py direct build/nvq8-direct --physical "$root"/q8pilot.{batch,apple,amd}
python3 -BO "$f"/guard_report.py build/nv-peak.so build/nvq8-split --physical "$root"/q8pilot.{batch,apple,amd}
python3 -BO benchmarks/nv_q8_evidence.py --current-kernels --full "$root"
OMP_NUM_THREADS=1 python3 -BO benchmarks/nv_byte.py --check --fixture "$root"
```

The last command exercises both link layouts. For new timings see
[archived studies and exclusions](../benchmarks/README.md#inkling-expert-dots).

### Ordered RMSNorm

The [portable checks](ordered-mean.md) need no model. The synthetic
[Apple repeat](inkling-rms.md) is retained as scale words. The second
command adds x86 AVX2 and AVX-512, GCC and sanitizer tests on z.

```sh
make mean-portable inkling-portable
make mean-extended
python3 -BO tests/inference/inkling/rms_probe.py build/rms-probe-mpfr --show
python3 -BO benchmarks/mean_evidence.py --show
```

The evidence reader requires matching source by default and regenerates
the synthetic timing inputs. Use `--historical` only to check the frozen
records in isolation. For the private model measurements, run the
[Inkling recorder](#inkling-2-mini) through phases 24 and 25 first.
The reader checks full binary payloads. `--export NEW_PATH` also writes
the per-device input and output rows. To repeat only the synthetic
measurement on the M5 Pro, the following compile and run need the
same `INC` and `LIB` but no model. Run the MPFR reader on the host with
the pinned verification shell using a copy of the private log.

```sh
python3 -BO "$f"/rms.py "$root"
export VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
clang++ -std=c++17 -Wall -Wextra -Werror -O2 -fno-fast-math -ffp-contract=off \
  -isystem "$INC" "$f"/rms_probe.cpp -L"$LIB" -Wl,-rpath,"$LIB" \
  -lllama -lggml -lggml-base -o .local/inkling/norm
.local/inkling/norm > "$root"/norm.log
python3 -BO "$f"/rms_probe.py build/rms-probe-mpfr --log "$root"/norm.log --show
```

The [controlled CPU protocol](../benchmarks/mean-plan.md) uses z, core
14, one thread and the Linux build of the same ggml release.
Set `INC` to its header directory and `capture` to a private copy of
`ink-cpu24`. The loaded Zen 4 dispatch library, base library and header
must have the recorded hashes. The binaries are specific to this
machine. Stop other heavy work and use a clean local revision before
timing. Each output directory must be new.

```sh
export OMP_NUM_THREADS=1
make -j1 mean-bench GGML_INCLUDE="$INC"
python3 -BO benchmarks/mean.py --fixture "$capture" --check
python3 -BO benchmarks/mean_evidence.py --objects --full "$capture"
for layout in mean mean-alt; do
  python3 -uBO benchmarks/mean.py --fixture "$capture" --cpu 14 \
    --layout "$layout" --out ".local/repeat-$layout"
  python3 -BO benchmarks/record.py ".local/repeat-$layout" --show
done
```

The two committed sessions used the driver's default capture directory
and outputs `.local/lead/mean/mean` and `.local/lead/mean/mean-alt`.
The frozen evidence reader expects those recorded arguments. A new
timing session has its own provenance.

### Ordered signed reductions

The [signed sum and dot tests](ordered-sums.md) need no weights.
`signed-portable` always exercises the split guard. The x86 targets
require the selected ISA and FMA. `signed-extended` also uses GCC,
sanitizers and all four contraction masks. `signed-faults` only needs
Clang and compares deliberate source substitutions with a clean build.

```sh
make -j1 signed-portable signed-faults
make -j1 signed-avx2 signed-avx512
make -j1 signed-extended
```

To isolate a contraction policy on arm64 macOS or on a generic x86-64
Linux target, run at the source root with Python 3.10 or newer.
On macOS use the Xcode Clang selected by `xcrun`. Bit 0 requests a
fused lower endpoint, bit 1 a fused upper endpoint.

```sh
mkdir -p build
for mode in 0 3; do
  clang -std=c11 -Wall -Wextra -Werror -O3 -fno-fast-math -ffp-contract=off \
    -fno-lto -fno-math-errno -Ikernels -DAS_IF_SIGNED_FMA="$mode" \
    tests/kernels/ordered_sum.c -lm -o "build/signed-$mode" || exit 1
  python3 -BO tests/kernels/ordered_sum.py portable "build/signed-$mode" \
    --mutations --fma "$mode" || exit 1
done
```

Compare both trace hashes with `SIGNED_SPLIT` and `SIGNED_FUSED`
in [the CI driver](../tools/ci.py). For the numerical model use
`make -j1 pin-decoded replay proof-coverage`.

For the [signed compiler prototype](ordered-sums.md#automatic-versioning-in-llvm)
use x86-64 Linux and the pinned LLVM. The first command includes both
plugin orders, the x87 boundary and the forced-acceptance mutant.
The second also executes x86-64-v3 and znver5 code.

```sh
make -j1 signed-llvm
make -j1 signed-llvm-extended
opt -load-pass-plugin=build/OrderedSum.so -passes=as-if-ordered-sum \
  -verify-each -S tests/llvm/ordered_sum.ll -o build/signed-sum.ll
clang -O3 -fpass-plugin=build/OrderedSum.so -S -emit-llvm \
  tests/llvm/ordered_sum.c -o build/signed-loops.ll
```

To reproduce the missing target check in a checkout of `85690f5a`,
build both plugins there and run `python3 -BO tests/kernels/ordered_target.py`.

### Ordered compiler trial

See [the compiler contract and losses](ordered-llvm.md). The scale
test has a portable implementation. The pass tests require x86-64
Linux and the pinned LLVM. The extended compiler command executes
x86-64-v3 and znver5 code.

```sh
make -j1 scale-portable
make -j1 ordered-llvm
make -j1 scale-extended ordered-llvm-extended
python3 -BO benchmarks/ordered_evidence.py --show
clang -O3 -fno-math-errno -ffp-contract=off -fno-fast-math \
  -fpass-plugin=build/OrderedMean.so -S -emit-llvm \
  tests/llvm/ordered_mean.c -o build/ordered-loop.ll
```

The evidence reader verifies the archived artifacts and all paired
blocks and regenerates the synthetic cases. By default it checks
kernel, driver and local recipe sources. Global make settings and
external libraries are pinned to the trial revision. For an archive
alone use `--historical`. For a full check, use z and the private inputs
and environment from [the RMSNorm run](#ordered-rmsnorm). `--objects`
checks the compiled objects and linked timers. The following timing
loop is for a quiet host with a clean checkout. Use new output
directories. The [plan](../benchmarks/ordered-plan.md) specifies which
comparisons to run and when to exclude a session.

```sh
export OMP_NUM_THREADS=1
make -j1 ordered-bench GGML_INCLUDE="$INC"
python3 -BO benchmarks/ordered.py --fixture "$capture" --check
python3 -BO benchmarks/ordered_evidence.py --objects --full "$capture"
for layout in ordered ordered-alt; do
  python3 -uBO benchmarks/ordered.py --fixture "$capture" --cpu 14 \
    --layout "$layout" --out ".local/repeat-$layout"
  python3 -BO benchmarks/record.py ".local/repeat-$layout" --show
done
```

The archived sessions used the default fixture and outputs
`.local/lead/optmean/ordered` and `.local/lead/optmean/ordered-alt`.

### Qwen3 replay

[Scope, controls and results](qwen.md). For a fast offline check, run
`make check-dot16 qwen-ledger`. With the historical revisions available
locally, `python3 -BO tests/inference/qwen/ledger.py --sources` also
checks embedded file hashes against the indicated commits. A valid log
does not substitute for executing the probes.

The early CPU BF16 runs at all sizes are attributed to `8f338233`.
They have no embedded source hashes, so `--sources` cannot check that
attribution. The 1.7B FP16 CPU and T4 bundles use `8f338233`. The T4
4B bundle uses `98286f1e`. The later CPU and L4 8B bundles use `e610c80a`. Use `91c8455a` or later for the offline transfer analysis.
The host used Linux on a 9950X, CPython 3.14.6, NumPy 2.5.5, PyTorch
2.16.0+cpu, tokenizers 0.21.4 and Transformers 4.51.3. The latter
two are needed for the official implementation check. Use an isolated
environment with those packages. On this host one can run the following
from the checkout with that environment's Python. Pinning a CPU is
optional for functional checks. The selected core must be available.

```sh
q=tests/inference/qwen
base=.local/refs
out=.local/qwen-run
umask 077
mkdir -p .local
mkdir "$out"
export HF_HUB_OFFLINE=1 TRANSFORMERS_OFFLINE=1 TOKENIZERS_PARALLELISM=false
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
for scale in 1.7B 4B 8B; do
    python3 -B "$q/checkpoint.py" "$scale" --base "$base" --fetch
    taskset -c 15 python3 -B "$q/verify.py" "$scale" --base "$base"
done
taskset -c 15 python3 -B "$q/study.py" 4B cpu bf16 --base "$base" --prompts sequence code
taskset -c 15 python3 -B "$q/study.py" 8B cpu bf16 --base "$base" --prompts sequence code
taskset -c 15 python3 -B "$q/readout.py" --base "$base"
taskset -c 15 python3 -B "$q/paths.py" --base "$base"
taskset -c 15 python3 -B "$q/study.py" 8B cpu bf16 --base "$base" \
    --export "$out/prefix.bin" --tile 32 --aligned --prompts sequence code repeat held \
    --plans repeat batch reverse split sdpa >"$out/host.log"
```

The explicit `--fetch` downloads missing public files directly, independently
of the Transformers offline setting. All three require about 29 GB of
local storage. Omit it with cached files. The studies consume fixed IDs.
For the 1.7B CPU BF16 run use only `sequence`. Its FP16 run uses
`--prompts sequence code`. The schedule defaults are a same-input
repeat, batch, reversed batch order, last-token split, one token at a
time, SDPA and row-by-row linear operations.

For authorized, private Colab jobs use the CA environment described
[above](#offline-and-private-accelerator-pilots) where needed. Prepare and hash
each bundle before allocation. Check usage, quota, price and reserve
first. In CLI 0.8.1, `run` creates and terminates a runtime. Check
termination even after a successful experiment and stop only your own
session on failure. A timeout is not evidence of release.

```sh
python3 -B tests/colab/bundle.py qwen >"$out/gpu.py"
colab usage
colab run -s asif-small --gpu T4 --timeout 480 "$out/gpu.py" 1.7B cuda fp16 \
    --fetch --prompts sequence code >"$out/t4-small.log"
colab run -s asif-medium --gpu T4 --timeout 480 "$out/gpu.py" 4B cuda fp16 \
    --fetch --tile 32 --prompts sequence code story >"$out/t4-medium.log"
colab usage
```

The L4 experiment requires the local prefix. Use a fresh session name
and an empty private output directory for each replication. The bundle
checks the expected prefix digest before running. Keep a separate
wall-clock limit for allocation and execution. CLI `--timeout` limits time without output. The shell
`timeout` sets an overall execution limit. For an early checkpoint,
use the download command in a second terminal with a different
destination after `exchange cuda` appears. A partial transfer without
the final schedule records cannot pass the full check. Run the CPU analysis after releasing the remote runtime.

```sh
python3 -B tests/colab/bundle.py exchange "$out/prefix.bin" >"$out/transfer.py"
colab usage
(
    set -eu
    name=asif-cross
    colab new -s "$name" --gpu L4
    trap 'colab stop -s "$name"' EXIT
    colab upload -s "$name" "$out/prefix.bin" asif-origin.bin
    rc=0
    timeout 825 colab exec -s "$name" --timeout 240 -f "$out/transfer.py" >"$out/gpu.log" || rc=$?
    if grep -q '^exchange cuda ' "$out/gpu.log"; then
        colab download -s "$name" asif-report.bin "$out/gpu.bin"
    fi
    exit "$rc"
)
colab usage
taskset -c 15 python3 -B "$q/study.py" 8B cpu bf16 --base "$base" \
    --exchange-only --foreign "$out/gpu.bin" --export "$out/cpu.bin" >"$out/return.log"
taskset -c 15 python3 -B "$q/exchange.py" "$out/prefix.bin" "$out/cpu.bin" "$out/gpu.bin" \
    --logs "$out/host.log" "$out/return.log" "$out/gpu.log" --base "$base"
```

Frame creation is exclusive. Use a new path for a retry. The last step
expects both native greedy paths to match the fixed continuation inputs.
It rejects a changed trajectory so it cannot silently relabel a forced
step as greedy. A different software stack can legitimately fail that
check. The runtime, compiler and device records are in the compressed
logs, readable with `gzip -dc`.

### Exact head replay

[Contract and evidence](exact-head.md). For the synthetic controls,
Lean audit and replay without downloading weights run the following
inside the shell on z.

```sh
make head-test check-dot16 qwen-ledger
LEAN_NUM_THREADS=1 make proof
LEAN_NUM_THREADS=1 lake env "$(lean --print-prefix)/bin/leanchecker" \
    --fresh --verbose AsIf.Optimizations.HeadAccess
llvm-objdump -d build/head-screen | grep -E 'vpmovsxbw|vpdpwssd|vpmovsxdq'
```

For the model run use the Qwen3 setup above, with the pinned 8B files,
the same `q`, `out` and `base` variables and a fresh paths directory.
Saving the states also saves per-token outputs. Keep both private.

```sh
taskset -c 15 python3 -B "$q/paths.py" --base "$base" --save "$out/paths"
taskset -c 15 python3 -BO "$q/screen.py" --base "$base" \
    --states "$out/paths" --frame "$out/head-16.bin" > "$out/screen.txt"
cmp "$q/evidence/screen.txt" "$out/screen.txt"
shard=model-00005-of-00005.safetensors
file="$base/Qwen/Qwen3-8B/$shard"
build/head-screen "$file" --bounds < "$out/head-16.bin" > "$out/head-zen5.bin"
sha256sum "$file" "$out"/head-*.bin
```

For the Apple check, keep the relative paths of `kernels/head.h` and
`tests/inference/qwen/screen.c`. Use the same frame and final shard.
On the second host set `q`, `file` and `out` appropriately and verify
the shard and frame before comparing the resulting files. Use the
[manifest](../tests/inference/qwen/models.json) for the shard and the
[recorded digests](exact-head.md#measured-pruning-on-saved-states)
for the frame and result.

```sh
mkdir -p build
clang -std=c11 -O3 -fno-fast-math -ffp-contract=off -mcpu=native \
    "$q/screen.c" -o build/head-screen
clang -std=c11 -O3 -fno-fast-math -ffp-contract=off -mcpu=native \
    -DASIF_HEAD_PORTABLE -fno-vectorize -fno-slp-vectorize "$q/screen.c" -o build/head-scalar
for variant in screen scalar; do
    "build/head-$variant" "$file" --bounds < "$out/head-16.bin" > "$out/interval-$variant.bin" || exit 1
done
cmp "$out/interval-screen.bin" "$out/interval-scalar.bin"
shasum -a 256 "$out/interval-screen.bin"
```

Compare the native interval file directly to `head-zen5.bin` on
return. A failed process can have written a valid prefix. For the
small trace check, build `trace3.c` with the same floating-point flags
and `-fno-lto` and pass the binary path to `python3 -BO "$q/trace3.py"`
from a checkout with the sibling Python modules. The test requires
no model files.

### Smol paged replay

Use the pinned [Q4_0 weights](../VERIFICATION.md). The synthetic tests
can run without the model, so require a matching file before drawing a
conclusion about inference.

```sh
model=.local/refs/smol-q4_0.gguf
python3 -BO -c 'import sys; sys.path.insert(0,"tests/inference"); import replay; replay.check_weight(replay.MODEL)' || exit 1
make llm-paged-attn build/test-llm-smol-serve
build/test-llm-smol-serve "$model" --trace build/sampled.bin
sha256sum build/sampled.bin
```

On the M5 Pro we built `tests/kernels/llm_paged_attn.c` and
`tests/kernels/llm_smol_serve.c` directly with `clang -std=c11
-Wall -Wextra -Werror -O3 -fno-fast-math -ffp-contract=off -fno-lto
-mcpu=native -pthread` and `-lm`. Use the same file and arguments,
then compare the two traces with `cmp`. See [the study](paged-attention.md)
for the distinction between a per-host schedule check and a cross-host
comparison. Both CPU tests are correctness checks.

### Finite draw replay

[Arithmetic and proofs](sampling.md) · [Conditional paths](sampling-paths.md).
Run from the checkout in the pinned shell. The first group uses no weights.
Full sweeps count outcomes and are independent of timing conditions.

```sh
make smol-coupled smol-law smol-seeds smol-translation
python3 -BO tests/inference/joint.py tests/inference/evidence/held.json.gz
make translation-all
nix develop .#oracle --command make translation-mpfr
umask 077
python3 -BO tests/inference/seeds.py --sweep build/seed-intervals
python3 -BO tests/inference/seeds.py --sweep build/direct-intervals --plain
cmp build/{seed-intervals,direct-intervals}/seeds.txt
```

The seed runner resumes completed 2²⁶-seed partitions with the same
transition and executable digests. Use a new directory for independent
replication. `smol-seeds` checks small direct ranges and the identity
and coverage of the full retained report. `translation-all` enumerates
the domain in C. `translation-mpfr` runs the second coordinate scan and
checks the candidate on every pair. The M5 Pro runs used Clang 21 with
`-std=c11 -Wall -Wextra -Werror -O3 -fno-fast-math -ffp-contract=off
-fno-lto -mcpu=native -pthread` and `-lm`. Build `coupled.c`, `law.c`,
`seeds.c` and `translation.c` in `tests/inference` as `build/smol-NAME`
and use the Python drivers with the same paths. The Apple seed run used
`--plain`. The MPFR run used the Ryzen.

To regenerate conditional data, first follow [Qwen3 replay](#qwen3-replay)
for the 8B weights and CPU packages. The Smol control additionally
requires the [sampled trace](#smol-paged-replay). Keep raw output
private. Use a fresh directory. In this example CPU 15 is available.

```sh
q=tests/inference/qwen
base=.local/refs
umask 077
mkdir -p .local
out=$(mktemp -d .local/finite.XXXXXXXX)
export HF_HUB_OFFLINE=1 TRANSFORMERS_OFFLINE=1 TOKENIZERS_PARALLELISM=false
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
make build/bf16-readout build/smol-law build/smol-seeds
taskset -c 15 python3 -B "$q/paths.py" --base "$base" --save "$out/paths"
python3 -BO tests/inference/law.py --smol build/sampled.bin --all-rows \
    --qwen "$out/paths" >"$out/draws.txt"
cmp "$out/draws.txt" tests/inference/evidence/draws.txt
taskset -c 15 python3 -B "$q/branch.py" --base "$base" --out "$out/first" --steps 2
taskset -c 15 python3 -B "$q/branch.py" --base "$base" --out "$out/first" --steps 4
taskset -c 15 python3 -B "$q/branch.py" --base "$base" --out "$out/second" --steps 4 --reverse
diff -qr -x manifest.json "$out/first" "$out/second"
python3 -BO tests/inference/joint.py "$out/tree.gz" --capture "$out/first" --steps 4 --certify-all
python3 -BO tests/inference/joint.py "$out/other.gz" --capture "$out/second" --steps 4
taskset -c 15 python3 -B "$q/seeded.py" --base "$base" >"$out/seed6.txt"
taskset -c 15 python3 -B "$q/seeded.py" --base "$base" --reverse >"$out/reverse.txt"
cmp "$out/seed6.txt" "$out/reverse.txt"
cmp "$out/seed6.txt" "$q/evidence/seed6.txt"
```

The original captures at `344953f4` use Python 3.14.6, PyTorch
2.16.0+cpu, NumPy 2.5.5 and one CPU thread. The pinned uncompressed
JSON includes source and probe identities. Recompilation or a different
Python version can change that identity. Compare `rows` directly when
replaying from another build and record any manifest differences.
`--certify-held` restricts the slow check to the four nodes of the
selected seeded prefix. `--certify-all` also checks every other node.
For the live intervention at `3af42a1a` tokenizer verification uses
`tokenizers` 0.21.4. The separate seed sweeps and live checks use a
frozen ledger. Replacing the ledger with a new capture would change
the experiment.

### Reduction probes and CUDA staged reciprocal

For the [tree study](projection-order.md) and [cubic pilot](staged-root.md#sharing-the-estimate-on-a-physical-t4)
the following needs neither model downloads nor GPU access.

```sh
make reduction-order staged-grid
python3 -BO benchmarks/cubic.py --current
python3 -BO -m unittest discover -s benchmarks -p test_cubic.py
```

With `file` and `out` from the 8B screen, check the predictions on
the original inputs as follows. The two files should also match the
concatenation of the captured `fp1.bin` and `fp16.bin` when available.

```sh
set -eu
for m in native integer; do
    build/head-orders "$file" "$m" <"$out/head-16.bin" >"$out/orders-$m.bin"
    printf '%s  %s\n' fff76a71b11f831986ed6924e41650dcb6c93a30479afe1f7138e7ce91930c7e \
        "$out/orders-$m.bin" | sha256sum -c -
done
cmp "$out/orders-native.bin" "$out/orders-integer.bin"
```

For a new private physical run, prepare both programs locally. Follow
the usage, CA and private runtime instructions above. Use a fresh
session name and directory. The following costs accelerator units.

```sh
set -eu
umask 077
d=$(mktemp -d build/cubic.XXXXXXXX)
s="asif-$(basename "$d" | tr . -)"
python3 -BO tests/cross/trees.py --write "$d/asif-cubic-probes.bin"
python3 -BO tests/colab/bundle.py cubic >"$d/pilot.py"
colab usage
(
    colab new -s "$s" --gpu T4
    trap 'colab stop -s "$s"' EXIT
    colab upload -s "$s" "$d/asif-cubic-probes.bin" asif-cubic-probes.bin
    colab exec -s "$s" --timeout 360 -f "$d/pilot.py" >"$d/t4.txt"
    awk '$1=="piece" {print $2}' "$d/t4.txt" >"$d/pieces"
    while read -r name; do
        [[ $name =~ ^asif-(scores|cubic-times|cubic-code)\.[0-9]{2}$ ]]
        colab download -s "$s" "$name" "$d/$name"
    done <"$d/pieces"
)
colab sessions
colab usage
python3 -BO tests/colab/transfer.py assemble "$d" "$d/t4.txt" --part cubic
```

Assembly verifies the transfer including its final marker. Then run
`python3 -BO benchmarks/cubic.py --capture "$d"` to check the
new observations against the same device and experiment specification.
Review any differences in device identity, code and counts. This mode
does not establish the provenance of a new transcript.

### Page selection

From this checkout in the pinned shell, extract just the old headers
and compile the [one-head and standalone probes](inference-audit.md#page-selection-after-loop-vectorization).
Use Bash. The one-head loop below reports all disagreements and returns
failure if any output was incorrect.

```bash
set -eu
mkdir -p build/pages-old
for h in llm_paged_attn llm_transformer llm_rmsnorm llm_quantdot; do
  jj file show -r 75a79f767b77 kernels/x86_64/$h.h >build/pages-old/$h.h
done
cc=(env -u NIX_ENFORCE_NO_NATIVE clang -std=c11 -O3 -march=native
    -fno-fast-math -ffp-contract=off -fno-lto -Ibuild/pages-old)
"${cc[@]}" tests/llvm/page_lookup.c -S -emit-llvm -o build/page-original.ll
"${cc[@]}" tests/llvm/page_lookup.c -o build/page-original
"${cc[@]}" tests/inference/page_tail.c -lm -o build/page-tail-old
rc=0
build/page-original 1 2 || rc=1
for b in {1..32}; do
  for t in {1..32}; do
    build/page-tail-old "$b" "$t" || rc=1
  done
done
test "$rc" = 0
```

Repeat with `-fno-vectorize` added to the compiler flags for a control.
Run `make page-compiler-repro` to isolate the compiler from the application. It exits nonzero on an incorrect result. The standalone source retains the original loop. Its
result characterizes the compiler in use.
