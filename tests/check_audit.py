"""Mutation tests for the proof-source checks. Run under lake env after make proof."""

import subprocess
import tempfile
from pathlib import Path


def reject(cwd, marker):
    result = subprocess.run(
        ["lean", "-j1", "-DwarningAsError=true", Path("tests/Audit.lean").resolve()],
        cwd=cwd,
        capture_output=True,
        text=True,
        check=False,
    )
    lines = result.stdout + result.stderr
    if result.returncode == 0 or marker not in lines or "as-if: audited" in lines:
        raise ValueError(f"audit did not reject {marker!r} as expected\n{lines[:800]}")


def main():
    # Deliberately use the already built .oleans from the real checkout.
    # No source under test or Lake dependency is modified.
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        cwd = Path(tmp)
        proof = cwd / "AsIf"
        proof.mkdir()
        reject(cwd, "missing root proof source AsIf.lean")
        (cwd / "AsIf.lean").touch()
        reject(cwd, "imported proof without source: AsIf.")
        (proof / "CIProbe.lean").write_text("theorem extraProof : True := True.intro\n")
        reject(cwd, "proof file outside the AsIf import closure: AsIf/CIProbe.lean")
    print(
        "proof coverage rejected a missing root, missing imports on disk and an orphan"
    )


if __name__ == "__main__":
    main()
