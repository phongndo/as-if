# Work on proofs with lean-beam

[Run the checks](running.md) · [Trust in a pass](verification-tiers.md)

[lean-beam](https://github.com/leanprover/lean-beam) keeps a Lean server warm for a
checkout. Goals, diagnostics and trial tactics then come back without a build.
[`tools/beam.py`](../tools/beam.py) pins one commit of it and runs it on this repository,
on this machine or on another one.

It helps to write a proof. It does not accept one. A proof counts after `make proof` or
`make proof-real`, the axiom audits and the `leanchecker` replay, as before.

## Set up a machine

```sh
direnv exec . python3 -B tools/beam.py install
```

This fetches the pinned commit, checks its hash, and builds it with the Lean version of
[`lean-toolchain`](../lean-toolchain) in `~/.cache/as-if/lean-beam`. It adds nothing to
`~/.local/bin`, to elan or to the settings of an agent. A new pin or a new Lean version
goes to its own folder. The commit must list our Lean version as validated, or the
installation stops.

A new workspace has no build outputs. `tools/beam.py seed` copies those of the default
workspace, which shares the disk blocks on APFS and btrfs.

## The loop

```sh
python3 -B tools/beam.py start                          # AsIf
python3 -B tools/beam.py start --real                   # real/, with Mathlib
python3 -B tools/beam.py sync AsIf/Foo.lean             # diagnostics, and a version number
python3 -B tools/beam.py todo AsIf/Foo.lean 1           # every sorry, with its goal
python3 -B tools/beam.py goals before AsIf/Foo.lean 1 41 2
python3 -B tools/beam.py run-at AsIf/Foo.lean 1 41 2 "omega"
python3 -B tools/beam.py stop
```

- Save the file, then `sync`. Every later command takes the version that `sync` returned.
- Lines and characters count from 0.
- `run-at` tries a tactic and changes no file. Read `result.success` and the goals that are
  left. Neither alone is a proof: `sorry` also leaves no goal.
- Both projects set `warningAsError`, so `sync` reports a `sorry` as an error. That is
  expected while a proof is open.
- Send a tactic block of several lines with `--stdin`.
- A path under `real/` selects the session with Mathlib.
- After an edit, `save` the file before you go on to one that imports it, and `refresh` an
  importer that is open already. Otherwise `sync` of the importer fails with
  `syncBarrierIncomplete`, and its `recovery_plan` names the files to save.
- `close` a file that is done. Each open file holds one Lean process with its imports.

The other commands and their results are described in the
[skill of lean-beam](https://github.com/leanprover/lean-beam/blob/01079ce9225eaa5ec16e1c9ce381696983d5e072/skills/lean-beam/SKILL.md).

## Saved modules and the build

`save` writes the module that the server has checked into `.lake/build`, so that a file
that imports it can go on. Lake then takes it for its own output and does not elaborate it
again. An acceptance build must not rest on that. So `tools/beam.py` notes every save in
`.lake/build/beam-saved.json` of the project, where each copy of the modules brings the list
along. [`tools/lean_build.py`](../tools/lean_build.py), which every Make recipe
uses in place of `lake build`, drops those modules before it builds. It stops with an error while a session of the checkout runs, and no
session can start while it builds.

It does not guard what reads the modules after the build, such as the axiom audit and
`leanchecker`. So start no session in a checkout until make has finished.

A `lean-beam` that is called past this tool notes nothing. Use a clean checkout for the
final check then, or remove `.lake/build`.

## On another host

```sh
python3 -B tools/beam.py --host y start --real
python3 -B tools/beam.py --host y sync real/AsIfReal/Foo.lean
python3 -B tools/beam.py --host y push AsIf/Bar.lean AsIf/Baz.lean
python3 -B tools/beam.py --host y stop --real
```

`y` is a name from `rex hosts`. The command runs in the workspace of the same name under
`~/code/worktrees` there. Make it once, on that host:

```sh
cd ~/code/as-if && jj workspace add ~/code/worktrees/NAME -r main
cd ~/code/worktrees/NAME && direnv exec ~/code/as-if python3 -B tools/beam.py seed
```

A command that names a Lean file copies that file to the host first. It copies nothing
else and brings nothing back, so edit on one side only, and `push` the other files that you
changed. The direnv environment is that of `~/code/as-if` on the host, which has to be
approved there.

## After a crash

`stop` and `pause` also end a session whose supervisor was killed. If lean-beam itself died,
`start` fails and prints the `generation` of the record that is left. Check that no Lean
process of the checkout remains, then run `tools/beam.py recover --generation NUMBER`, with
`--real` for that project.

## Benchmarks come first

A Lean server costs memory, and CPU time while it works. Before a timing run, stop all
sessions of the host and keep new ones out:

```sh
python3 -B tools/beam.py --host a pause "Arm timing until 23:45"
python3 -B tools/beam.py --host a resume
```

`pause` returns when the last session has ended. Files stay as they are, and `start` brings
a session back.

On the reference host `z` a session or an installation can start only from minute 40 of an
hour. It holds a build slot of [`tools/zlock.py`](../tools/zlock.py), and it is stopped at
minute 56 or as soon as a quiet lease waits. Keep sessions that should stay warm on a Mac.

## MCP

`tools/beam.py mcp` serves lean-beam's MCP tools on standard input and output, for a client
that runs on the same host. It obeys `pause` and the schedule too. Register it for one
checkout, not for the user:

```sh
claude mcp add --scope local lean-beam -- \
    direnv exec "$HOME/code/as-if" python3 -B "$PWD/tools/beam.py" mcp
```

A client on `z` should use the commands above with `--host`, because the server would end
with every window. `make proof` treats every module that was built since such a server
started as saved by it, and builds it again. That covers this checkout only, so give the
server no other workspace root.
