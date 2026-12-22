"""Mutation tests for the proof-source checks. Run under lake env after make proof.

The optional arguments name another package's root and audit, as `make proof-real` does.
"""

import subprocess
import sys
import tempfile
from pathlib import Path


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


def main(root="AsIf", audit="tests/Audit.lean"):
    audit = Path(audit).resolve()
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


if __name__ == "__main__":
    main(*sys.argv[1:])
