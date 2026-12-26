"""Rebuild the object proofs with valid but weaker transport theorems."""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

CONTROLS = (
    # The hypotheses allow this theorem to ignore the actual machine code.
    (
        "(same : model = actual) (run : P model) : P actual := same ▸ run",
        "(_same : model = actual) (run : P model) : P model := run",
        "missing extracted bytes",
    ),
    # Decode the model instead of the literal bytes.
    (
        """(same : model = actual) (decoded : decode model = some ops) (run : P ops) :
    ∃ program, decode actual = some program ∧ P program :=
  ⟨ops, (congrArg decode same.symm).trans decoded, run⟩""",
        """(_same : model = actual) (decoded : decode model = some ops) (run : P ops) :
    ∃ program, decode model = some program ∧ P program :=
  ⟨ops, decoded, run⟩""",
        "missing shared decoded program",
    ),
    # Correct decoding, but execution is stated for a different expression.
    (
        "decode actual = some program ∧ P program",
        "decode actual = some program ∧ P ops",
        "missing shared decoded program",
    ),
)


def check(lean, code, proof, directory, reason):
    root = Path(directory).resolve()
    env = dict(
        os.environ, LEAN_PATH=os.pathsep.join([str(root), os.environ["LEAN_PATH"]])
    )
    (root / "LeafContracts.lean").write_text(code)
    (root / "CheckObjects.lean").write_text(proof)
    for module in ("LeafContracts", "CheckObjects"):
        compiled = subprocess.run(
            [
                *lean,
                f"--root={root}",
                "-o",
                root / f"{module}.olean",
                root / f"{module}.lean",
            ],
            check=False,
            env=env,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        if compiled.returncode:
            raise ValueError(f"control {module} must compile: {compiled.stdout}")
    audit = subprocess.run(
        [*lean, "tests/isa/AuditObjects.lean"],
        check=False,
        text=True,
        capture_output=True,
        env=env,
    )
    errors = [
        line
        for line in audit.stdout.splitlines()
        if not line.startswith("ELF literal ")
    ]
    if (
        audit.returncode != 1
        or audit.stderr
        or not re.fullmatch(
            rf"tests/isa/AuditObjects\.lean:\d+:\d+: error: {reason} in Extracted\.as_if_\w+",
            "\n".join(errors),
        )
    ):
        raise ValueError(f"expected {reason}, got {errors}{audit.stderr}")


def main():
    lean = [sys.argv[1], "-j1", "-DwarningAsError=true"]
    original = Path("tests/isa/LeafContracts.lean").read_text()
    proof = Path("build/leaf/CheckObjects.lean").read_text()
    for before, after, reason in CONTROLS:
        if original.count(before) != 1:
            raise ValueError(f"stale control: {before}")
        with tempfile.TemporaryDirectory(dir="build") as directory:
            check(lean, original.replace(before, after), proof, directory, reason)
    # A reflexive equality still compiles and the transport application
    # retains all hypotheses. The object must carry literal data.
    reflexive, count = re.subn(
        r"^(theorem object_as_if_rmsnorm_sq_rvv_step : (\S+) = )\[.*\] := by decide \+kernel$",
        r"\1\2 := rfl",
        proof,
        flags=re.MULTILINE,
    )
    if count != 1:
        raise ValueError("stale reflexivity control")
    with tempfile.TemporaryDirectory(dir="build") as directory:
        check(lean, original, reflexive, directory, "nonliteral object bytes")
    # The compressed return alone satisfies Finishes, for the wrong function.
    short, count = re.subn(
        r"^(theorem Returns\.as_if_axpby_rvv_step : LeafReturns\.RISCV\.Finishes )\[.*\] :=",
        r"\1[0x82, 0x80] :=",
        proof,
        flags=re.MULTILINE,
    )
    if count != 1:
        raise ValueError("stale return control")
    with tempfile.TemporaryDirectory(dir="build") as directory:
        check(lean, original, short, directory, "wrong return statement")
    print(f"CheckObjects rejected {len(CONTROLS) + 2} altered theorem statements")


if __name__ == "__main__":
    main()
