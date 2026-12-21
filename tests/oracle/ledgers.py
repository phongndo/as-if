"""Validate the complete binary32 sweeps named in the public evidence index."""

import re
from pathlib import Path

from cases import FUNCTIONS
from sweep import DOMAIN, digest, inspect

HERE = Path(__file__).parent / "evidence/full"
# Review this binding when adding or replacing coverage. It covers all
# source/binary/ledger triples, including their association to functions.
INDEX = "01bbdaff459b11df7ebea34b7b14bf8944871221aa7a23f70a4b79c16d79cf0b"
PENDING = {"k1ef"}


def verify():
    data = (HERE / "index.tsv").read_bytes()
    if digest(data) != INDEX:
        raise ValueError("unreviewed change to oracle evidence index")
    rows = data.decode("ascii").splitlines()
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
    if (
        len(set(FUNCTIONS)) != len(FUNCTIONS)
        or seen & PENDING
        or seen | PENDING != set(FUNCTIONS)
        or seen != {path.stem for path in HERE.glob("*.gz")}
    ):
        raise ValueError("coverage archive list mismatch")
    print(
        f"individually complete ledgers for {len(seen)} of {len(FUNCTIONS)} functions, index={INDEX}"
    )


if __name__ == "__main__":
    verify()
