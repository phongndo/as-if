# Working on as-if

These rules apply to every person and program that changes this repository.

## Scope and priorities

- `as-if` is a research and verification lab, not a supported end-user library
  or out-of-tree compiler plugin. Proven, high-impact wins are meant to be
  upstreamed into tools people already use (such as LLVM, GCC,
  `llama.cpp`/`ggml`, or standard math libraries) or shared as reusable Lean
  proofs.
- Prefer work with real end-to-end impact or real upstream bugs over small
  micro-benchmark gains. Check [ROADMAP.md](ROADMAP.md) and
  [docs/optimization-portfolio.md](docs/optimization-portfolio.md) before
  starting new work.
- Benchmark against the strongest realistic baseline (e.g., SLEEF, repacked
  `llama.cpp` VNNI, or stock vectorized LLVM) and measure end-to-end impact
  when claiming application or model speedups. Label weak baselines explicitly.
- Do not trust a single-session speedup below ~15% without a second
  independent session; identical code drifts between sessions
  ([docs/retime.md](docs/retime.md)).
- Do not build packaging, bindings, or distribution layers until a component
  beats or matches its strongest real baseline and has clear user demand.

## Start

1. Check `jj status`, `jj workspace list` and `jj log -r @-`. Keep changes you
   did not make. A fresh Git clone needs `jj git init --colocate` once.
2. Run `direnv exec . make doctor` in an approved checkout, or
   `nix develop --command make doctor` elsewhere. It verifies the versions
   pinned by `flake.lock` and `lean-toolchain`. Do not change global tools.
3. Keep scratch files in the ignored `.local/`, `build/` or `.lake/`. Keep
   builds independent of other checkouts, and leave those checkouts alone.

## Check a change

Run the narrowest check that covers the change, then its CI tier. The
[run guide](docs/running.md) has the rest.

| Changed | Run |
| --- | --- |
| Lean | `make proof`, then `make replay` |
| x86 assembly or its byte proof | `make x86-text row-text cpu packed`, or the matching targets in `kernels/targets.mk` |
| Scalar math core | `make math-core-cr`, and `make oracle-coverage`, which names the ledgers to renew |
| AVX-512 math core | `make oracle-vector-sweep`, then archive it with `tests/oracle/vector_record.py` |
| NEON or Metal math core | its [sweep](docs/running.md#independent-math-reference), then archive it with `tests/oracle/ports_record.py` |
| RISC-V or AArch64 assembly | `nix develop .#cross --command python3 -B tests/cross/leaves.py` |
| LLVM pass | its `-ir`, `-proof` and `-native` targets, and `make llvm-lowering` |
| Evidence or benchmark tools | `make bench-test evidence` |
| A test or checker | `python3 -B tests/mutations.py` |
| A Make target used by CI | `python3 -BO tools/ci.py inventory > tools/ci-targets.txt`, after reviewing the difference |
| Markdown | `python3 -B tools/links.py` |

`bash tools/ci.sh TIER` runs a whole tier in a clean checkout. The tiers are
`proofs`, `kernels`, `evidence` and `sweeps`. Full `make check` needs AVX-512
with BF16 and VNNI.

## Evidence

- Follow the [review procedure](VERIFICATION.md#reviewing-a-finding).
  Keep [claim coverage](docs/claim-coverage.md) in sync with the register.
  Run `make claim-review` and inspect every changed entry before updating
  the inventory. Keep evidence for the timed path separate from model proofs.
- State the inputs, rounding modes, exceptional values and outputs that a
  theorem or test covers. Read the statement and its hypotheses, not its name.
- Lean proofs may use only `propext`, `Classical.choice` and `Quot.sound`. No
  `sorry`, `admit`, `native_decide`, new axioms or unproved bridges. Import
  every module through `AsIf.lean` and add new root namespaces to
  `tests/Audit.lean`. Pass `leanchecker` an exact module name. The pinned
  `bv_decide` can add native axioms, so keep the audit on.
- [`tools/beam.py`](docs/lean-beam.md) may guide the work on a proof. Its goals, tactic
  results and saved modules are not evidence.
- Treat the specification, instruction semantics, code bytes, ABI, bounds and
  scheduling as separate claims with separate evidence.
- A timeout is unknown, a skipped check is not a pass, and a sample is not
  exhaustive. Report all three.
- A new check must fail on a wrong implementation. Show that it does.
- Keep minimal counterexamples, failed hypotheses and regressions.
- Some sources are pinned by hash to archived measurements. When a pin breaks,
  restore the source or renew the evidence. Never edit only the hash.

Record the revision, command, flags, hardware and failures with each result.
Follow the [benchmark protocol](benchmarks/README.md), and time only on a
quiet host.

## Documentation

- Put assumptions beside the code or theorem. Put the experiment, its limits
  and its counterexamples in one page under `docs/`, linked from the
  [research guide](docs/README.md).
- Every number needs a link to a tracked archive, test or theorem. Update the
  [claim register](docs/claim-register.md) when a claim changes status.
- Keep the README free of results, commands beyond setup, and progress notes.
- Leave session logs and private notes in `.local/`.

## Needs the maintainer's explicit approval

Pushing, releasing, publishing, changing visibility, contacting upstream
projects, spending money, and changing credentials or machine settings. Local
jj commits are fine. Keep unpublished source, traces and model weights in
their approved scope. Check provenance and licenses before reusing outside
code.

## Parallel work

- One lead owns the integration workspace, the scope and the final claims.
- Give each writer its own jj workspace or a disjoint list of files. A worker
  does not delegate, move bookmarks, push or edit another checkout. Send it only
  its task and the evidence it may see, without broad permission overrides.
- Base workspaces on one frozen commit and create them one at a time. Before
  removing one, account for its commits, logs and ignored files. Never remove
  or rewrite a workspace you did not create.
- Run at most two compilation jobs and one heavy build or replay at once.
  Start no new build below 8 GiB of free memory. Use `tools/zlock.py`
  (`--mode build|heavy|quiet`) to coordinate shared slots and quiet-host
  benchmark leases across workspaces.
- A lean-beam session is a running Lean server. Stop yours when you are done, and
  `tools/beam.py pause` a host before you time on it.
- The lead verifies a worker's result before relying on it.

`tools/worker.py` (`prepare`, `path`, `list`, `inspect`, `remove`, `run`)
automates isolated jj workspaces and shared-file policy checks from any lead
workspace. Its `--help` describes it.
