"""Mutation tests for the proof-source checks. Run under lake env after make proof.

With `--sources` only the texts of the sources are checked, which needs no Lean.

The optional arguments name another package's root and audit, as `make proof-real` does. For `real/`
they also plant defects in a theorem that C defines every operation of a function.
"""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

# Lean can accept a proof that the kernel never saw, or drop the error of one that failed, and the
# audit then sees nothing. So a source may set only these options, and never use these words.
OPTIONS = {
    "Elab.async",
    "autoImplicit",
    "exponentiation.threshold",
    "maxHeartbeats",
    "maxRecDepth",
    "simprocs",
    "synthInstance.maxHeartbeats",
    "synthInstance.maxSize",
}
WORDS = ("skipKernelTC", "guard_msgs", "addDeclWithoutChecking")

# Lean can run other code for a definition than the one that the proofs are about. A test that runs
# the definition, as those of the decoders do, then says nothing about the proofs.
# A command can also write its code into the tables of the compiler, with functions of IR and LCNF.
RUNS = re.compile(
    r"\bimplemented_by\b|[iI]mplementedBy|\bextern\b|\bcsimp\b|declMapExt|\bcpass\b"
    r"|\bIR\b|\bLCNF\b|\bsave(?:Base|Mono|Impure)\w*"
)

# The only places where a source may have one of these words, each of them once. `func`, `table` and
# `evalAs` are opaque, so no proof knows their values. `SET` is in the commands that run the
# executor, and the code of `cfg` there only lacks what the called functions need and give. The two
# places in Optimizations are comments on the IR of LLVM.
SET = "Lean.setImplementedBy c.constName! run.constName!\n"
# The audits read the table of `implemented_by` and say in a comment what they do not see.
READS = (
    "Compiler.implementedByAttr.ext.getModuleEntries env idx do\n",
    "`declMapExt` of `Lean.IR`, `baseExt` and `monoExt` of `LCNF`), or what a pass with `cpass` ",
    "the tables of `LCNF` without one of the words.",
)
PLACES = {
    "AsIf/GPU/PTX64/Start.lean": (
        "@[implemented_by funcUnsafe] opaque func ",
        "@[implemented_by tableUnsafe] opaque table ",
    ),
    "AsIf/Machine/Lift.lean": ("@[implemented_by evalUnsafe]\nopaque evalAs ", SET),
    "AsIf/Machine/Loop.lean": (SET,),
    "AsIf/Optimizations/ChainCheck.lean": ("parsing IR and generating machine code",),
    "AsIf/Optimizations/OrderedStripes.lean": ("No claim about IR matching",),
    "tests/Audit.lean": READS,
    "Audit.lean": READS,
}


def hidden(text):
    """What in a proof source could hide a proof that the kernel did not accept."""
    names = re.findall(r"\bset_option\s+([\w.]+)", text)
    found = [n for n in names if n not in OPTIONS and not n.startswith("linter.")]
    return found + [w for w in WORDS if w in text]


def replaced(path, text):
    """What in the source at `path` could make Lean run other code for a definition."""
    for place in PLACES.get(path, ()):
        text = text.replace(place, " ", 1)
    return RUNS.findall(text)


def check_places():
    """Texts that `replaced` has to refuse, in every file, and those that it may accept."""
    planted = (
        "@[implemented_by g] def f (n : Nat) : Nat := n",
        "@[inline,\n  implemented_by g]\ndef f (n : Nat) : Nat := n",
        "attribute [local implemented_by g] f",
        "run_cmd Lean.setImplementedBy `f `g",
        "open Lean.Compiler in\nrun_cmd implementedByAttr.setParam `f `g",
        '@[extern "g"] def f (n : Nat) : Nat := n',
        "@[csimp] theorem f_eq : @f = @g := rfl",
        "run_cmd modifyEnv fun env => Lean.IR.declMapExt.addEntry env d",
        "@[cpass] def pass : PassInstaller := .append #[]",
        "run_cmd liftCoreM do modifyEnv fun env => IR.addDeclAux env d",
        "run_cmd liftCoreM do discard <| (IR.addDecl d).run {} |>.run {}",
        "run_cmd liftCoreM do (d : Decl .pure).saveBase",
        "run_cmd modifyEnv (Lean.Compiler.LCNF.saveMonoDeclCore · d)",
        "def «/-» := 1\nrun_cmd liftCoreM do d.saveMono",
    )
    if replaced("AsIf/X86/Micro.lean", "def saved := 1"):
        raise ValueError("the source check refuses a name that is none of the words")
    for path in ("AsIf/X86/Micro.lean", "tests/isa/X86Micro.lean", *PLACES):
        known = "".join(PLACES.get(path, ()))
        if replaced(path, known):
            raise ValueError(f"the source check refuses what {path} may do")
        for text in (*planted, *PLACES.get(path, ())):
            if not replaced(path, known + text):
                raise ValueError(f"the source check accepts {text!r} in {path}")
    for path, places in PLACES.items():
        for text in places:
            if not replaced("AsIf/X86/Micro.lean", text):
                raise ValueError(f"the source check accepts {text!r} outside {path}")


def check_sources(root):
    for text in (
        "set_option debug.skipKernelTC true in\ntheorem t : False := x",
        "set_option\n  debug.byAsSorry true",
        "#guard_msgs (drop error) in\ntheorem t : 1 = 2 := by decide",
    ):
        if not hidden(text):
            raise ValueError(f"the source check accepts {text!r}")
    check_places()
    paths = [Path(f"{root}.lean"), *sorted(Path(root).rglob("*.lean"))]
    # The files that run the definitions. The audit does not import them, so only this reads them.
    paths += (
        sorted(Path("tests").rglob("*.lean"))
        if root == "AsIf"
        else [Path("Audit.lean")]
    )
    for path in paths:
        text = path.read_text()
        if found := hidden(text):
            raise ValueError(f"{path} could hide a proof that failed: {found}")
        if found := replaced(path.as_posix(), text):
            raise ValueError(f"{path} could run other code than it proves: {found}")
    print(
        f"{len(paths)} proofs and tests set only known options and replace no other code"
    )


def reject(cwd, audit, marker):
    result = subprocess.run(
        ["lean", "-j1", "-DwarningAsError=true", audit],
        cwd=cwd,
        capture_output=True,
        text=True,
        check=False,
    )
    lines = result.stdout + result.stderr
    if result.returncode == 0 or marker not in lines or ": audited " in lines:
        raise ValueError(f"audit did not reject {marker!r} as expected\n{lines[:800]}")


# A module, the text that a defect replaces in it, the new text and what the audit has to say.
PROOF = "theorem as_if_log_cr_is_defined (fuel : Nat) (x : W64) :"
DEFINED = [
    (None, "", "", "C defines every operation of "),
    (
        "AsIf/Math64/DefinedLog",
        PROOF,
        PROOF.removesuffix(" :") + " (_h : x = x) :",
        "AsIf.Math64.as_if_log_cr_is_defined has another statement",
    ),
    (
        "AsIf/Math64/DefinedLog",
        PROOF,
        PROOF.replace("is_defined", "was_defined"),
        "no theorem as_if_log_cr_is_defined",
    ),
]


def overlay(library, module, tmp):
    """The compiled `library` without `module`, as links in a new directory."""
    for folder in [Path(), *reversed(Path(module).parents[:-1])]:
        (tmp / folder).mkdir(exist_ok=True)
        for entry in (library / folder).iterdir():
            relative = entry.relative_to(library)
            if (
                relative not in Path(module).parents
                and entry.name.split(".")[0] != Path(module).name
            ):
                (tmp / relative).symlink_to(entry)
    return tmp


# Texts of a module in which Lean runs other code for `f`, and what the audit has to say. In the
# first one only the audit can see it, since the source has none of the words of `RUNS`.
F = "def g (n : Nat) : Nat := n + 1\ndef f (n : Nat) : Nat := n\n"
OTHER = [
    (
        F
        + """open Lean Elab Command in
elab "swap " f:ident g:ident : command => do
  let attr := mkIdent (.mkSimple ("implemented" ++ "_by"))
  elabCommand (← `(attribute [$attr:ident $g:ident] $f))
swap f g
""",
        "f runs the code of g",
    ),
    (F + "attribute [implemented_by g] f", "f runs the code of g"),
    (F + 'attribute [extern "g"] f', "f runs foreign code"),
    (
        """def h (n : Nat) : Nat := n
def f (n : Nat) : Nat := n
namespace Q
@[scoped csimp] theorem same : @f = @h := rfl
end Q
""",
        "f runs the code of h",
    ),
    ("def g : IO Nat := pure 5\n@[init g] def f : Nat := 4", "f runs the code of g"),
    (
        "unsafe def f._unsafe_rec (n : Nat) : Nat := n + 1\ndef f (n : Nat) : Nat := n",
        "f runs the code of f._unsafe_rec",
    ),
    # The same without a place in the source.
    (
        """open Lean Elab Command in
run_cmd liftCoreM do
  let nat := mkConst ``Nat
  addAndCompile <| .defnDecl {
    name := `f ++ .mkSimple "_unsafe_rec", levelParams := [], type := .forallE `n nat nat .default
    value := .lam `n nat (mkApp (mkConst ``Nat.succ) (.bvar 0)) .default
    hints := .opaque, safety := .unsafe }
def f (n : Nat) : Nat := n
""",
        "f runs the code of f._unsafe_rec",
    ),
    (
        """def F.cfg : Nat := 1
def F.cfgRun : Nat := 2
attribute [implemented_by F.cfgRun] F.cfg
""",
        "F.cfg runs the code of F.cfgRun",
    ),
    # The names that Lean uses for its own code, with another body.
    (
        """set_option genCtorIdx false in
inductive T | a (n : Nat) | b (n : Nat)
def T.ctorIdx._impl (_ : T) : Nat := 7
@[implemented_by T.ctorIdx._impl] def T.ctorIdx : T → Nat
  | .a _ => 0
  | .b _ => 1
""",
        "T.ctorIdx runs the code of T.ctorIdx._impl",
    ),
    # Nothing is wrong here.
    (
        """initialize r : IO.Ref Nat ← IO.mkRef 0
inductive T (α : Type) : Nat → Type
  | a (x : α) : T α 0
  | b (n : Nat) : T α n
partial def f (n : Nat) : Nat := if n = 1 then 1 else f (n / 2)
def g : Nat → Nat
  | 0 => 0
  | n+1 => g n
def h (n : Nat) : Nat := if n = 0 then 0 else h (n / 2)
termination_by n
decreasing_by omega
mutual
def even : Nat → Bool
  | 0 => true
  | n+1 => odd n
def odd : Nat → Bool
  | 0 => false
  | n+1 => even n
end
""",
        None,
    ),
]


def other_code(root, audit):
    """Run the second part of the audit on modules in which Lean runs other code for `f`."""
    if replaced("", OTHER[0][0]):
        raise ValueError("the first text has a word that the source check knows")
    part = re.split(r"\n(?=\S)", audit.read_text().split("run_cmd do\n")[2])[0]
    paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(":")]
    library = next(p for p in paths if (p / f"{root}.olean").exists())
    others = [str(p) for p in paths if p != library]
    lift = "import AsIf.Machine.Lift\n" if root == "AsIf" else ""
    good = "modules have only known entries"
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        tmp = Path(tmp).resolve()
        lib = tmp / "lib"
        lib.mkdir()
        overlay(library, f"{root}/CIProbe", lib)
        env = dict(os.environ, LEAN_PATH=":".join([str(lib), *others]))
        (tmp / "Part.lean").write_text(
            f"import Lean\n{lift}import {root}.CIProbe\nopen Lean\nrun_cmd do\n{part}\n"
        )
        for text, marker in OTHER:
            (tmp / "Planted.lean").write_text(f"import Lean\n{text}\n")
            olean = lib / root / "CIProbe.olean"
            subprocess.run(
                ["lean", "-o", olean, tmp / "Planted.lean"], env=env, check=True
            )
            result = subprocess.run(
                ["lean", "-DwarningAsError=true", tmp / "Part.lean"],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            lines = result.stdout + result.stderr
            if (result.returncode == 0) != (marker is None) or (
                (marker or good) not in lines
            ):
                raise ValueError(
                    f"audit did not say {marker or good!r} of {text!r}\n{lines[:800]}"
                )
    print(f"the audit found other code for a definition in {len(OTHER) - 1} modules")


def definedness(audit):
    """Run the last part of the audit against a library with a wrong proof in it."""
    head, _, _, part = audit.read_text().split("run_cmd do\n")
    head = head[: head.index("open Lean\n") + len("open Lean\n")]
    part = "run_cmd do\n" + part[: part.index("\n-- The statements")]
    paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(":")]
    library = next(p for p in paths if (p / "AsIf" / "Math64.olean").exists())
    for module, old, new, marker in DEFINED:
        with tempfile.TemporaryDirectory(dir="build") as tmp:
            tmp = Path(tmp).resolve()
            (tmp / "Part.lean").write_text(head + part)
            env = dict(os.environ)
            if module:
                lib = tmp / "lib"
                lib.mkdir()
                overlay(library, module, lib)
                text = (Path("..") / f"{module}.lean").read_text()
                if text.count(old) != 1:
                    raise ValueError(f"no single place for a defect in {module}")
                (tmp / "Planted.lean").write_text(text.replace(old, new))
                olean = lib / f"{module}.olean"
                subprocess.run(["lean", "-o", olean, tmp / "Planted.lean"], check=True)
                others = [str(p) for p in paths if p != library]
                env["LEAN_PATH"] = ":".join([str(lib), *others])
            result = subprocess.run(
                ["lean", "-DwarningAsError=true", tmp / "Part.lean"],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
        lines = result.stdout + result.stderr
        if (result.returncode == 0) != (module is None) or marker not in lines:
            raise ValueError(f"audit did not say {marker!r} as expected\n{lines[:800]}")
    print(
        "the audit found a proof of defined C with a hypothesis and one that is missing"
    )


def main(root="AsIf", audit="tests/Audit.lean"):
    audit = Path(audit).resolve()
    check_sources(root)
    Path("build").mkdir(exist_ok=True)
    # Deliberately use the already built .oleans from the real checkout.
    # No source under test or Lake dependency is modified.
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        cwd = Path(tmp)
        proof = cwd / root
        proof.mkdir()
        reject(cwd, audit, f"missing root proof source {root}.lean")
        (cwd / f"{root}.lean").touch()
        reject(cwd, audit, f"imported proof without source: {root}.")
        (proof / "CIProbe.lean").write_text("theorem extraProof : True := True.intro\n")
        orphan = f"proof file outside the {root} import closure: {root}/CIProbe.lean"
        reject(cwd, audit, orphan)
    print(
        "proof coverage rejected a missing root, missing imports on disk and an orphan"
    )
    other_code(root, audit)
    if root == "AsIfReal":
        definedness(audit)


if __name__ == "__main__":
    if sys.argv[1:] == ["--sources"]:
        check_sources("AsIf")
    else:
        main(*sys.argv[1:])
