"""Require that the message about a stop of the symbolic executor names the place where it stops.

Run from the repository root in the pinned shell after `make proof`:

    python3 -B tests/machine/stops.py [--library]

`Diag.run` in AsIf/Machine/Lift.lean is a second copy of `Sym.run`, with a mark at each failure.
No proof uses it, so nothing but this script notices when it has other cases than `Sym.run`.

The script runs both on small functions that are made up here. Each of them needs one case of
`Sym.run`. One is a PTX text with a conditional branch, and with little fuel it stops behind the
branch. The two results must be the same program, or, if the executor stops, have the same tests
with the same ends. The message must be the one given here. Then the script takes one case after the
other out of a private copy of Lift.lean, and each time the function for this case has to fail. The
checkout is not changed.

With `--library` it compares the two for each program in the library that comes from `lift_program`,
`short_program` or `ptx_lift`, with the fuel of the program and with little fuel, so that all of
them stop somewhere. It takes no function with a loop of its own, `lift_loops`.
"""

import re
import sys
import tempfile
from pathlib import Path

from order import BUILT, ROOT, lean

LIFT = "AsIf/Machine/Lift"

TEXT = b""".visible .func  (.param .b32 func_retval0) made_up(
\t.param .b32 made_up_param_0
)                                       // @made_up
{
\t.reg .pred \t%p<2>;
\t.reg .b32 \t%r<5>;

// %bb.0:
\tld.param.b32 \t%r1, [made_up_param_0];
\tsetp.eq.b32 \t%p1, %r1, 0;
\tmov.b32 \t%r4, %r1;
\t@%p1 bra \t$L__BB0_2;
// %bb.1:
\tadd.rn.f32 \t%r2, %r1, %r1;
\tand.b32 \t%r4, %r2, 1;
$L__BB0_2:
\tst.param.b32 \t[func_retval0], %r4;
\tret;
                                        // -- End function
}
"""

COMPARE = """\
open AsIf.Machine AsIf.Machine.Sym

/-- The ends of a program, each with the tests on the way. -/
def ends (l : List Bool) : Prog → List (List Bool × Prog)
  | .bind _ _ k | .need _ k | .any _ _ k | .peek _ _ _ k | .put _ _ _ k | .heap _ _ _ _ k => ends l k
  | .test _ y n => ends (true :: l) y ++ ends (false :: l) n
  | p => [(l, p)]

/-- The same end. `Sym.run` does not name the place of each stop, and then it is 0. -/
def sameEnd : List Bool × Prog → List Bool × Prog → Bool
  | (l, .fail i), (m, .fail j) => l = m && (i = 0 || i = j)
  | (l, p), (m, q) => l = m && p = q

/-- Whether `Diag.run` does what `Sym.run` does. -/
def agree (C : Cfg) (tags : List (Nat × Tag)) (fuel : Nat) : Bool :=
  let p := C.prog tags fuel
  let q := Diag.prog C tags fuel
  if Diag.bad p then
    let l := ends [] p
    let m := ends [] q
    l.length = m.length && (l.zip m).all fun (a, b) => sameEnd a b
  else p = q
"""

SMALL = (
    """\
import AsIf.GPU.PTX64.Proof

"""
    + COMPARE
    + """
namespace AsIf.GPU.PTX64
ptx_function MadeUp [] {size} {text}
end AsIf.GPU.PTX64

/-- A function with these instructions. The first argument is register 0, and the link is 91. -/
def made (l : List Insn) : Cfg where
  dec := fun _ i => l[i]?
  code := ⟨l.length, 0, 0⟩
  rom := ⟨0, 0, 0⟩
  entry := 0
  sp := 90
  frame := 0
  mod := 0
  link := some 91
  mode := fun _ => true
  ret := 91
  calls := fun _ => none
  cut := fun _ => none
  obs := []
  text := some ⟨fun i => l[i]?, fun _ _ => rfl⟩

def back : Insn := ⟨0, [], .goto (.reg 91)⟩
def ptx : Cfg := AsIf.GPU.PTX64.MadeUp.plain [] AsIf.GPU.PTX64.MadeUp.keep AsIf.GPU.PTX64.noTable
  [] ⟨0, [(0, .half)], [(387, .s, 32)], 0, [], true, false⟩

/-- Name, function, arguments, fuel, and the start of the message. -/
def cases : List (String × Cfg × List (Nat × Tag) × Nat × String) := [
  ("ptx", ptx, [(0, .half)], 100, ""),
  ("behind", ptx, [(0, .half)], 6, "0x8: no fuel left\\n0x6: no fuel left"),
  ("choice", made [⟨0, [], .goto (.tr .sel (.reg 0) (.image 2) (.image 1))⟩, back,
    ⟨0, [.guard (.const 0)], .jump 1⟩], [], 100, "0x2: fault unless 0"),
  ("branch", made [⟨0, [], .branch (.reg 0) 1⟩, back], [(0, .s)], 100, "0x0: branch on r0"),
  ("fuel", made [⟨0, [], .jump 1⟩, ⟨0, [], .jump 0⟩], [], 3, "0x1: no fuel left"),
  ("end", made [⟨0, [], .jump 7⟩], [], 100, "0x7: no instruction"),
  ("settle", made [⟨0, [.junk 1], .jump 1⟩, ⟨0, [], .goto (.reg 1)⟩], [], 100, ""),
  ("loose", {{ made [⟨0, [.set 1 (.un (.zext 32) (.reg 0))], .jump 1⟩, back] with
    loose := fun i => if i = 0 then [0] else [] }}, [(0, .s)], 100, ""),
  ("observed", {{ made [⟨0, [.junk 5], .jump 1⟩, back] with obs := [5] }}, [], 100, ""),
  ("import", {{ made [⟨0, [.load 1 8 (.image 8), .set 91 (.image 0)], .jump 1⟩,
    ⟨0, [], .goto (.reg 1)⟩] with imports := [(112, 8, ⟨3, [], [], 0, [], false, false⟩)] }},
    [], 100, "")]

def main : IO Unit := do
  for (name, C, tags, fuel, start) in cases do
    let said := Diag.report C tags fuel
    let good := agree C tags fuel && said.startsWith start && said.isEmpty == start.isEmpty
    IO.println s!"{{if good then "good" else "BAD"}} {{name}}: {{(said.replace "\\n" " ").quote}}"
"""
)

LIBRARY = (
    """\
import AsIf

"""
    + COMPARE
    + """
open Lean Meta Elab Command Term

/-- `prune` is after the executor, and it is not compared. -/
def executor? (e : Expr) : Option (Expr × Expr × Expr) :=
  (e.find? (·.isAppOfArity ``Cfg.prog 3)).map fun e => (e.getArg! 0, e.getArg! 1, e.getArg! 2)

run_cmd liftTermElabM do
  let mut good : Nat := 0
  let mut bad : Nat := 0
  let all := (← getEnv).constants.fold (init := #[]) fun l n c => match n, c with
    | .str _ "prog_eq", .thmInfo c => l.push (n, c)
    | _, _ => l
  for (n, c) in all do
    -- `Sym.prog_eq` is about all programs
    let some (_, l, _) := c.type.eq? | continue
    let some (C, tags, fuel) := executor? l | throwError "{{n}} is not about the executor"
    let C ← plainCallees C
    for f in [fuel, mkRawNatLit 7, mkRawNatLit 60] do
      if ← evalAs Bool (mkConst ``Bool) (mkApp3 (mkConst ``agree) C tags f) then good := good + 1
      else
        bad := bad + 1
        logInfo m!"DIFFERENT: {{n}} with fuel {{f}}"
  logInfo m!"compared: {{good}} the same, {{bad}} different"
"""
)

# A case of `Sym.run`, the text without it, and the functions above that need it.
DEFECTS = {
    "a branch with two targets": (
        "match Exp.choice a with",
        "match (none : Option (Exp × Nat × Nat)) with",
        {"ptx", "behind", "choice"},
    ),
    "an unknown register in a jump": (
        "| none => settle a st fun st =>\n",
        "| none =>\n",
        {"settle"},
    ),
    "`Cfg.loose`": (
        "    loosen C off st fun st => match C.insn off with\n",
        "    match C.insn off with\n",
        {"loose"},
    ),
    "an imported function": (
        "match C.import? i with",
        "match (none : Option (Nat × Nat × Call)) with",
        {"import"},
    ),
    "an unknown register at the end": (
        "  orMark (Sym.finish st pc rs)\n",
        "  orMark (match collect st rs with | some l => .stop ⟨pc, l, st.mem⟩ | none => .fail 0)\n",
        {"observed"},
    ),
}


CASES = {
    "ptx",
    "behind",
    "choice",
    "branch",
    "fuel",
    "end",
    "settle",
    "loose",
    "observed",
    "import",
}


def run(work, lib):
    """The names of the functions with a bad result, and all lines."""
    source = work / "Stops.lean"
    source.write_text(
        SMALL.format(size=len(TEXT), text=hex(int.from_bytes(TEXT, "little")))
    )
    status, out = lean(lib, "-DwarningAsError=true", "--run", source)
    lines = re.findall(r"^(good|BAD) (\w+): .*$", out, re.MULTILINE)
    if status or len(lines) != len(CASES) or {n for _, n in lines} != CASES:
        sys.exit(f"the made-up functions do not run: {out[:2000]}")
    return {n for s, n in lines if s == "BAD"}, out


def planted(work, name, old, new):
    """The built modules, with this change in Lift.lean. The later ones stay."""
    lib = work / f"lib{name}"
    here = Path()
    for part in Path(LIFT).parts:
        (lib / here).mkdir(parents=True)
        for x in (BUILT / here).iterdir():
            if x.name != part and not (part == "Lift" and x.name.startswith("Lift.")):
                (lib / here / x.name).symlink_to(x)
        here /= part
    text = (ROOT / f"{LIFT}.lean").read_text()
    if text.count(old) != 1:
        sys.exit(f"{text.count(old)} places of {old!r} instead of one")
    source = work / f"source{name}" / f"{LIFT}.lean"
    source.parent.mkdir(parents=True)
    source.write_text(text.replace(old, new))
    status, out = lean(
        lib, "-R", work / f"source{name}", "-o", lib / f"{LIFT}.olean", source
    )
    if status:
        sys.exit(f"the changed file does not compile: {out[:1000]}")
    return lib


def library(work):
    source = work / "Library.lean"
    source.write_text(LIBRARY.format())
    status, out = lean(BUILT, source)
    print(out.strip())
    last = re.search(r"compared: (\d+) the same, (\d+) different", out)
    return 0 if status == 0 and last and int(last[1]) and last[2] == "0" else 1


def main():
    with tempfile.TemporaryDirectory() as name:
        work = Path(name).resolve()
        if sys.argv[1:] == ["--library"]:
            return library(work)
        if sys.argv[1:]:
            sys.exit(__doc__)
        bad, out = run(work, BUILT)
        print(out.strip(), flush=True)
        if bad:
            return 1
        print(f"Stop diagnostics agree on {len(CASES)} functions", flush=True)
        status = 0
        for i, (what, (old, new, needs)) in enumerate(DEFECTS.items()):
            bad, out = run(work, planted(work, i, old, new))
            found = needs == bad
            status |= not found
            print(
                f"without {what}: {'found' if found else 'NOT found'} "
                f"by {', '.join(sorted(bad)) or 'none'}",
                flush=True,
            )
    return status


if __name__ == "__main__":
    sys.exit(main())
