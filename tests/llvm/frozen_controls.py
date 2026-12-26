"""Compile true but irrelevant theorems and require a specific audit failure.

Run after the original CheckFrozen has passed the same audit. Each
changed statement must elaborate without a warning before testing it.
"""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

DIFFERENCE = "difference_f32_3f000000_ogt"
AUDIT = "tests/llvm/AuditFrozen.lean"
CONTROLS = (
    (
        DIFFERENCE,
        (("fun x y z =>", "fun x y _ =>"), ("y.toNat z.toNat", "y.toNat x.toNat")),
        f"wrong source or hypotheses in CheckFrozen.{DIFFERENCE}",
    ),
    (
        "root_f32_ole",
        (("(nan : BitVec 32)", "(_ : False) (nan : BitVec 32)"),),
        "wrong source or hypotheses in CheckFrozen.root_f32_ole",
    ),
    (
        "bad_difference",
        (
            ("let run :=", "let _run :="),
            ("run 0#32 0xbf800000#32 0x3f800000#32 = true", "true = true"),
        ),
        f"evaluation omitted changed expression for {DIFFERENCE}",
    ),
    (
        "bad_root",
        (("run 0xff800000#32 0xbf800000#32", "run 0xff800000#32 0xc0000000#32"),),
        "wrong witness for root_f32_ole",
    ),
    (
        "bad_root",
        (("valid f z.toNat", "valid f (z &&& 0).toNat"),),
        "wrong split operand in root_f32_ole",
    ),
)


def altered(text, name, edits):
    start = text.index(f"theorem {name} ")
    end = text.index("\n\n", start)
    statement = text[start:end]
    for old, new in edits:
        if statement.count(old) != 1:
            raise ValueError(f"expected one edit in {name}: {old}")
        statement = statement.replace(old, new)
    return text[:start] + statement + text[end:]


def main():
    lean = [sys.argv[1], "-j1", "-DwarningAsError=true"]
    original = Path("build/CheckFrozen.lean").read_text()
    for name, edits, reason in CONTROLS:
        with tempfile.TemporaryDirectory(dir="build") as directory:
            root = Path(directory).resolve()
            path = root / "CheckFrozen.lean"
            path.write_text(altered(original, name, edits))
            subprocess.run(
                [*lean, f"--root={root}", "-o", path.with_suffix(".olean"), path],
                check=True,
            )
            audit = subprocess.run(
                [*lean, AUDIT],
                env=dict(
                    os.environ, LEAN_PATH=f"{root}{os.pathsep}{os.environ['LEAN_PATH']}"
                ),
                text=True,
                capture_output=True,
                check=False,
            )
            if (
                audit.returncode != 1
                or audit.stderr
                or not audit.stdout.strip().endswith(f"error: {reason}")
            ):
                raise ValueError(f"expected {reason} in {audit.stdout}{audit.stderr}")
    print(f"CheckFrozen rejected {len(CONTROLS)} altered theorem statements")


if __name__ == "__main__":
    main()
