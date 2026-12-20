# Working on as-if

The lead owns the integration workspace, scope and final claims. A worker
owns only its assignment in its own workspace. A worker never delegates,
changes bookmarks, pushes, or edits another checkout.

Work on numerical kernels, with [FP32 → BF16](docs/bf16.md) as the first
compiler and model-runtime target. Leave other
research checkouts and their jj workers intact. Keep builds self-contained.

## Where to document changes

Keep the root README a short introduction for new readers. Change it when
the project's purpose or main entry points change. Routine kernel, proof
and benchmark work should leave it alone. Keep implementation details,
specifications, command lists, progress updates and performance figures out.

- Put definitions and assumptions next to the code or theorem. Explain
  the experiment, counterexamples and limits in the relevant topic under
  `docs/`. Link a new study from [the research guide](docs/README.md).
- Put setup and reusable replay commands in [the run guide](docs/running.md).
  Keep benchmark protocols and supporting data under `benchmarks/`.
- Link to the source of a claim instead of copying results into an index.
  Keep private notes and agent logs in ignored `.local/`.

## Start here

1. At the checkout root, check `hostname -s`, `jj status`, `jj workspace list`
   and `jj log -r @-`. Preserve existing work. On a fresh Git clone run
   `jj git init --colocate` once. Skip initialization when jj is already configured.
2. Run `direnv exec . make doctor` in the approved main checkout. For a
   new workspace use `nix develop --command make doctor`. Verify the pinned
   versions after changing workspaces. No global toolchain changes.
3. Run `make check` inside the shell. Run `make replay cpu-all artifacts`
   for BF16 and `make gpu-isa` on the AMD host. `make gpu-soft` is a CPU
   control. `make ir asm exhaustive` targets the earlier image experiment.
   Record the exact revision, command, flags, hardware and failures.
4. Keep scratch data in ignored `.local/`, `build/`, or `.lake/`. Include
   small evidence, input hashes and replay commands with each conclusion.
   Keep builds independent of other research and compiler checkouts.

## What counts as evidence

- State which input bits, rounding modes, exceptional values and observable
  outputs a theorem covers. Inspect its statement and dependencies. No
  `sorry`, `admit`, `native_decide`, new axioms or unproved semantic bridges
  in the accepted proof. Import every proof through `AsIf.lean` and extend
  `tests/Audit.lean` for any new root namespace.
- The axiom whitelist is `propext`, `Classical.choice`, `Quot.sound`.
  Always specify `AsIf` or another exact module for `leanchecker`; this
  version can attempt a global replay when given flags alone.
- Check the numeric specification, instruction semantics, actual code bytes,
  ABI, bounds and scheduling separately. A source theorem, a cross-assembled
  object and a driver disassembly each provide different evidence. Publish
  the scope of each claim in the local report. Retain minimal counterexamples.
  A timeout is unknown. The pinned Lean's default `bv_decide` may introduce
  native axioms; the audit must stay enabled.
- Follow [the benchmark protocol](benchmarks/README.md). Time only on a
  quiet host. Report regressions and failed hypotheses with the wins.
- Do not publish, contact upstream, spend money on new services, change
  credentials or alter machine settings. The lead can checkpoint locally
  with jj. Remote pushes, releases and changes of visibility need explicit
  authorization. Keep unpublished source and traces inside their approved
  scope. Check provenance and licenses before reusing outside code.

## Optional parallel work

When using OpenCode, use its native subagents for independent reviews when possible.
`tools/worker.py` is a lead-only helper for isolated writers or CLI fallback.
It creates sibling jj workspaces under `~/.local/share/as-if/kernel-workers/`
and selects DeepSeek Flash Fast through OpenCode. Workspaces share
jj history, so they isolate file edits, not permissions. Send workers only
the assigned task and its allowed evidence. No broad permission overrides.

```sh
make agents
base=$(jj log -r @- --no-graph -T commit_id)
python3 tools/worker.py prepare bf16-a --base "$base"
python3 tools/worker.py run bf16-a --dry-run
```

Checkpoint the intended parent with `jj commit -m '…'` first if it has
uncommitted edits. Prepare each workspace serially against the same frozen
commit. Assign one owner per file. Keep run instructions and worker logs
outside version control. Use the ignored `.local/` directory for local
files. In Rex, give jobs explicit session and block targets and distinct
log paths.

For an authorized run, write the task to `.local/workers/bf16-a.txt`
and pass it on standard input:

```sh
python3 tools/worker.py run bf16-a <.local/workers/bf16-a.txt \
    >.local/workers/bf16-a.log 2>&1
```

Start one small task to confirm provider access. Then dispatch independent
tasks concurrently in bounded waves. Use one thread per worker. Keep at most
two compilation jobs active and one heavy build or replay. Check `free -h`,
`df -h .` and load between waves. Stop new builds if available RAM falls
below 8 GiB or swap grows persistently. Avoid duplicate dependency builds.
If model access fails, record the exact blocker without credentials and
continue locally. Do not silently switch providers.

After a worker exits, snapshot with `jj -R "$(jj workspace root --name bf16-a)" status`,
then inspect `jj diff -r bf16-a@` and the log. Verify useful work separately.
For an accepted edit, run `jj commit -m '…'` in the worker workspace and
record its new parent commit ID. In the clean lead workspace use
`jj duplicate --insert-before @ REV` to put a copy directly under the
lead's empty working change, or port selected changes deliberately. Inspect
`jj log` and `jj status` for conflicts. Never rewrite a live worker's parent.
Keep accepted revisions reachable, preserve useful logs and account for
ignored files before `jj workspace remove bf16-a` (this deletes the
workspace directory). Do not remove anyone else's workspace.
