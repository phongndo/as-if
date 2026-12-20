"""Validate the complete binary32 sweeps named in the public evidence index."""

import re
from pathlib import Path

from cases import FUNCTIONS
from sweep import DOMAIN, inspect

HERE = Path(__file__).parent / "evidence/full"


def verify():
    rows = (HERE / "index.tsv").read_text().splitlines()
    if rows[0].split() != ["function", "revision", "binary", "ledger"]:
        raise ValueError("unexpected coverage columns")
    seen = set()
    for row in rows[1:]:
        name, revision, binary, ledger = row.split("\t")
        if name not in FUNCTIONS or name in seen:
            raise ValueError(f"unknown or duplicate function: {name}")
        if not re.fullmatch("[0-9a-f]{40}", revision):
            raise ValueError(f"invalid source revision: {revision}")
        seen.add(name)
        program, facts = inspect(HERE / f"{name}.gz", name, 0, DOMAIN, 23)
        if program != binary or facts.split()[-1] != f"ledger={ledger}":
            raise ValueError(f"identity mismatch: {name}")
        print(name, revision[:8], f"checked={DOMAIN}", *facts.split()[:2])
    if not seen or seen != {path.stem for path in HERE.glob("*.gz")}:
        raise ValueError("coverage archive list mismatch")
    print(
        f"individually complete ledgers for {len(seen)} of {len(FUNCTIONS)} functions"
    )


if __name__ == "__main__":
    verify()
