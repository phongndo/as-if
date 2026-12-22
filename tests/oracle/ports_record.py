"""Tie the exhaustive runs on other processors to the ledger-checked scalar core.

Every driver runs all 100 functions on all 2^32 inputs and prints a digest of
the result words, described in neon_sweep.c. The interval ledgers cover the
x86-64 scalar core, so another processor that gives the same digests returned
the same words, with quiet NaNs counted as one. The NEON driver also compares
each lane with the Arm scalar core directly. This reader needs no device. It
fails when a swept source changes:

    python3 -B tests/oracle/ports_record.py --write PORT LOG CONTROLS COMPILER DEVICE

PORT is x86-64, neon, metal or cuda. CONTROLS is a log of runs with a planted
error. Each must report a wrong lane or print another digest.
"""

import argparse
import hashlib
import json
import re
from datetime import UTC, datetime
from pathlib import Path

from cases import FUNCTIONS

HERE = Path("tests/oracle")
RECORD = HERE / "evidence/ports-full.json"
SCALAR = "kernels/x86_64/math_core_cr.h"
COMMON = (str(HERE / "functions.inc"),)
CPU = (*COMMON, SCALAR, *(f"tests/{p}" for p in (
    "oracle/candidate.c", "oracle/neon_sweep.c", "sweep_threads.h")))  # fmt: skip
SOURCES = {
    "x86-64": CPU,
    "neon": (*CPU, "kernels/aarch64/math_core_neon.h"),
    "metal": (
        *COMMON,
        "kernels/metal/asif_math_core_cr.metal",
        "tests/oracle/metal_sweep.m",
    ),
    # The runner holds the compiler flags and adds the device qualifiers.
    "cuda": (*COMMON, SCALAR, "tests/colab/math_core.cu", "tests/colab/math_core.py"),
}
ROW = re.compile(r"(\w+) inputs=4294967296(?: wrong=(\d+))? scalar=([0-9a-f]{16})")


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def digests(rows):
    found = [m for row in rows if (m := ROW.fullmatch(row))]
    if len(found) != len(rows) or [m[1] for m in found] != FUNCTIONS:
        raise ValueError("not one complete row for each function")
    if any(int(m[2] or 0) for m in found):
        raise ValueError("a run reports wrong results")
    if len({m[3] for m in found}) != len(found):
        raise ValueError("two functions share a digest")
    return {m[1]: m[3] for m in found}


def verify(record):
    reference = digests(record["x86-64"]["results"])
    for port, run in record.items():
        if digests(run["results"]) != reference:
            raise ValueError(f"{port} differs from the x86-64 scalar core")
        caught = [m for row in run["controls"] if (m := ROW.fullmatch(row))]
        read = caught and len(caught) == len(run["controls"])
        if not read or not all(
            int(m[2] or 0) or m[3] != reference[m[1]] for m in caught
        ):
            raise ValueError(f"{port}: a planted error went unnoticed")
        if all(m[3] == reference[m[1]] for m in caught):
            raise ValueError(f"{port}: no planted error changed a digest")
        stale = [p for p in SOURCES[port] if run["sources"].get(p) != sha(p)]
        if stale:
            raise ValueError(f"rerun the {port} sweep for {stale}")


def rejects(record):
    try:
        verify(record)
    except ValueError:
        return True
    return False


def corrupted(record):
    for port, run in record.items():
        rows = run["results"]
        last = "0" if rows[0][-1] != "0" else "1"
        for change in (
            {"results": rows[1:]},
            {"results": [rows[0][:-1] + last, *rows[1:]]},
            {"results": [rows[0].replace("=4294967296", "=4294967295"), *rows[1:]]},
            {"controls": rows[:1]},
            {"controls": []},
            *({"sources": run["sources"] | {p: "0" * 64}} for p in SOURCES[port]),
        ):
            yield record | {port: run | change}


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "--write",
        nargs=5,
        metavar=("PORT", "LOG", "CONTROLS", "COMPILER", "DEVICE"),
    )
    write = parser.parse_args().write
    record = json.loads(RECORD.read_text()) if RECORD.exists() else {}
    if write:
        port, log, controls, compiler, device = write
        record[port] = {
            "date": datetime.now(UTC).date().isoformat(),
            "compiler": compiler,
            "device": device,
            "sources": {p: sha(p) for p in SOURCES[port]},
            "controls": Path(controls).read_text().splitlines(),
            "results": Path(log).read_text().splitlines(),
        }
        verify(record)
        RECORD.write_text(json.dumps(record, indent=1) + "\n")
        return
    # Alone, a changed x86-64 digest would have nothing to disagree with.
    if len(record) < 2:
        raise SystemExit("no second port to compare")
    verify(record)
    if not all(map(rejects, corrupted(record))):
        raise SystemExit("the reader accepted a corrupt record")
    for port, run in record.items():
        print(f"{port}: {len(run['results'])} functions on {run['device']}")


if __name__ == "__main__":
    main()
