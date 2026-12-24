---
name: lean-beam
description: Check goals, diagnostics and trial tactics of Lean files in as-if through a warm server, here or on a Mac, instead of rebuilding. Use when writing or repairing a proof in AsIf/ or real/.
---

# lean-beam in as-if

Use `tools/beam.py`, not a `lean-beam` from elsewhere: it pins the version, keeps session
files out of the checkout, and records what must be rebuilt. The
[guide](../../../docs/lean-beam.md) explains the setup, MCP and the reasons.

```sh
b() { python3 -B tools/beam.py --host y "$@"; }     # on a Mac itself: leave out --host
b status                                 # sessions, pause, pin
b start            # or: start --real    # AsIf, or real/ with Mathlib
b sync AsIf/Foo.lean                     # after every saved edit; returns the version
b todo AsIf/Foo.lean VERSION             # each sorry with its goal and position
b run-at AsIf/Foo.lean VERSION LINE CHAR "omega"     # 0-based; changes no file
printf 'intro h\nomega' | b run-at AsIf/Foo.lean VERSION LINE CHAR --stdin
b stop             # or: stop --real
```

- Do not start a session on `z` for longer work. It is refused before :40 and stopped at :56.
- If a command says `paused`, a benchmark runs. Wait, and do not `resume` another agent's pause.
- A `sorry` is an error here (`warningAsError`), so a file with one is never `save_ready`.
- A successful `run-at` is not a proof. Put the tactic in the file and `sync` it.
- `save` a file before you go on to one that imports it. If a `sync` fails with
  `syncBarrierIncomplete`, follow its `recovery_plan`.
- `stop` before any make target, and start no session until make has finished.
- The proof counts after `make proof` or `make proof-real`, the axiom audits and
  `leanchecker`, never on the word of lean-beam.
- Stop your sessions when you are done.
