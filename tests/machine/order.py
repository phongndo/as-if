"""Require that a proof about binary32 code does not depend on the names in its file.

Run from the repository root in the pinned shell after `make proof`:

    python3 -B tests/machine/order.py

Both sides of the last goal of a proof get one order of the operands of `+` and `*`, by `after32` of
AsIf/Machine/Math32/Float.lean. The first version of `after32` compared hashes of terms. Such a hash
depends on the names of the hypotheses, so a proof could pass in one file and fail in another.

The script takes the steps about `asif_mc_rto_add3` on x86-64, without the rule `Rto.mask_low` that
closes the last goals, in three files: with the names of the library, with other names in another
namespace after other steps, and with more hypotheses. The goals that are left must be the same in
all three, up to the changed names. Then it puts the old comparison into a private copy of
Float.lean, and the goals must differ. The checkout is not changed.

This is one function on one machine. It shows that the test sees the old fault, not that no other
rule depends on a name.
"""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BUILT = ROOT / ".lake/build/lib/lean"
FLOAT = "AsIf/Machine/Math32/Float"

NEW = """\
    let (c, xs) ← formOf a
    let (d, ys) ← formOf b
    if c != d then return c > d
    for x in xs, y in ys do
      if x != y then return (← x.getDecl).index > (← y.getDecl).index
    return false
"""
OLD = "    return (← plain a).hash > (← plain b).hash\n"

LEAN = """\
import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Rto
import AsIf.X86.Tables32
import AsIf.X86.Calls32

open AsIf AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace {space}

abbrev callees : Callees := []

abbrev loose (off : Nat) : List Nat :=
  let o := off - X86.Image32.asif_mc_rto_add3.offset
  cond (Nat.beq o 0x24) [28] <|
  cond (Nat.beq o 0x45) [20] <|
  []

lift_program F (fun c => {{ X64.cfg32 callees c with loose }}) X86.Calls32.asif_mc_rto_add3 4000

example {{E : Env}} {{Ab : State → Prop}} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_mc_rto_add3 X86.Calls32.asif_mc_rto_add3) := by
  refine X64.fn32_loose F.prog_eq F.checks h ?_{before}
  word_goal [{names}]
  word_cases [asif_mc_rto_add3, asif_df_2sum, Rto.low_mask, Rto.abs_even, Rto.even_and_abs,
    Rto.gt_of_ge, Rto.ge_of_ne, Rto.beq_not, Rto.true_beq, Rto.false_beq, Rto.fadd_even_nan,
    Rto.fadd_even_nan', Rto.fadd_odd_nan, Rto.fadd_odd_nan', ↓Rto.testFlt, ↓Rto.testFle,
    ↓Rto.testFeq, Rto.fadd_nan, Rto.fadd_nan', Rto.zero_number]
  run_tac
    for g in ← Lean.Elab.Tactic.getGoals do
      g.withContext do Lean.logInfo m!"goal: {{← Lean.instantiateMVars (← g.getType)}}"
  fail "the end of the test"
"""
MORE = "\n  have s : True := trivial; clear s" * 7
FILES = [
    {"space": "Plain", "before": "", "names": "high, low, corr"},
    {
        "space": "Another.Place",
        "before": MORE,
        "names": "other_high, other_low, other_corr",
    },
    {
        "space": "Plain",
        "before": "\n  obtain ⟨n, z⟩ : ∃ n : Nat, n = n := ⟨3, rfl⟩",
        "names": "high, low, corr",
    },
]


def lean(lib, *args):
    r = subprocess.run(
        ["lean", *args],
        capture_output=True,
        text=True,
        env=dict(os.environ, LEAN_PATH=str(lib)),
        cwd=ROOT,
        check=False,
    )
    return r.returncode, r.stdout + r.stderr


def plain(goal):
    """A goal without the prefix of the other names and without the marks of a hidden name."""
    goal = re.sub(r"✝[⁰¹²³⁴⁵⁶⁷⁸⁹]*", "", goal.replace("other_", ""))
    return re.sub(r"\s+", " ", goal).strip()


def goals(work, lib):
    """The goals that the three files leave."""
    out = []
    for i, x in enumerate(FILES):
        source = work / f"order{i}.lean"
        source.write_text(LEAN.format(**x))
        _, text = lean(lib, source)
        # Lean prints a position in front of an error, and none in front of a goal
        parts = re.split(r"^(?=goal: |\S+\.lean:\d+:\d+: )", text, flags=re.MULTILINE)
        found = [p for p in parts if p.startswith("goal: ")]
        errors = [p for p in parts if re.match(r"\S+\.lean:\d+:\d+: error", p)]
        if len(errors) != 1 or "the end of the test" not in errors[0] or not found:
            sys.exit(f"file {i} does not come to its end: {text[:1000]}")
        out.append([plain(g) for g in found])
    return out


def planted(work):
    """The built modules with the old `after32`. The later ones stay and call it by its name."""
    lib = work / "lib"
    here = Path()
    for part in Path(FLOAT).parts:
        (lib / here).mkdir(parents=True)
        for x in (BUILT / here).iterdir():
            # not the folder on the way to the file, and of the file nothing
            if x.name != part and not (part == "Float" and x.name.startswith("Float.")):
                (lib / here / x.name).symlink_to(x)
        here /= part
    text = (ROOT / f"{FLOAT}.lean").read_text()
    if text.count(NEW) != 1:
        sys.exit(f"{text.count(NEW)} places of the comparison instead of one")
    # below a root of its own, so that the module keeps its name
    source = work / "source" / f"{FLOAT}.lean"
    source.parent.mkdir(parents=True)
    source.write_text(text.replace(NEW, OLD))
    status, out = lean(lib, "-R", work / "source", "-o", lib / f"{FLOAT}.olean", source)
    if status:
        sys.exit(f"the old comparison does not compile: {out[:1000]}")
    return lib


def main():
    with tempfile.TemporaryDirectory() as name:
        work = Path(name).resolve()
        a, b, c = goals(work, BUILT)
        if not a == b == c:
            print("after32: the goals of the three files are DIFFERENT")
            return 1
        print(f"after32: the same {len(a)} goals in three files", flush=True)
        a, b, c = goals(work, planted(work))
        if a == b == c:
            print("the old comparison: NOT found, the goals are the same")
            return 1
        print("the old comparison: found, the goals are different")
    return 0


if __name__ == "__main__":
    sys.exit(main())
