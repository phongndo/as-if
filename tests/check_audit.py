"""Mutation tests for the proof-source checks. Run under lake env after make proof.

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


def hidden(text):
    """What in a proof source could hide a proof that the kernel did not accept."""
    names = re.findall(r"\bset_option\s+([\w.]+)", text)
    found = [n for n in names if n not in OPTIONS and not n.startswith("linter.")]
    return found + [w for w in WORDS if w in text]


def check_sources(root):
    for text in (
        "set_option debug.skipKernelTC true in\ntheorem t : False := x",
        "set_option\n  debug.byAsSorry true",
        "#guard_msgs (drop error) in\ntheorem t : 1 = 2 := by decide",
    ):
        if not hidden(text):
            raise ValueError(f"the source check accepts {text!r}")
    paths = [Path(f"{root}.lean"), *sorted(Path(root).rglob("*.lean"))]
    for path in paths:
        if found := hidden(path.read_text()):
            raise ValueError(f"{path} could hide a proof that failed: {found}")
    print(f"{len(paths)} proof sources set only known options")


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


def definedness(audit):
    """Run the second part of the audit against a library with a wrong proof in it."""
    head, _, part = audit.read_text().split("run_cmd do\n")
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
    if root == "AsIfReal":
        definedness(audit)


if __name__ == "__main__":
    main(*sys.argv[1:])
