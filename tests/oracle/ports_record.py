"""Tie the exhaustive runs on other processors to the ledger-checked scalar core.

Every driver runs all 100 functions on all 2^32 inputs and prints a digest of
the result words, described in neon_sweep.c. We compare the 64-bit digests
with the x86-64 scalar core, counting quiet NaNs as one. Multiple errors can
cancel. The NEON driver hashes the Arm scalar results and separately compares
every vector lane with them. This reader needs no device.

    python3 -B tests/oracle/ports_record.py --write PORT LOG CONTROLS COMPILER DEVICE

Start with x86-64, then add neon, metal and cuda in any order. Each port
needs a planted error that changes a digest. For NEON also plant a vector
error that leaves the scalar digest intact. Run without --write to verify
the complete record.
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


def parse_row(port, row):
    match = ROW.fullmatch(row)
    # Only neon_sweep.c (including its x86-64 build) reports a lane counter.
    cpu = port in {"neon", "x86-64"}
    if not match or (match[2] is not None) != cpu or match[1] not in FUNCTIONS:
        raise ValueError(f"{port}: invalid sweep row: {row}")
    return match[1], int(match[2] or 0), match[3]


def digests(port, rows):
    found = [parse_row(port, row) for row in rows]
    if [name for name, _, _ in found] != FUNCTIONS:
        raise ValueError("not one complete row for each function")
    if any(wrong for _, wrong, _ in found):
        raise ValueError("a run reports wrong results")
    if len({digest for _, _, digest in found}) != len(found):
        raise ValueError("two functions share a digest")
    return {name: digest for name, _, digest in found}


def verify(record, *, complete=True):
    if "x86-64" not in record or record.keys() - SOURCES.keys():
        raise ValueError("need the x86-64 reference and only known ports")
    if complete and (missing := SOURCES.keys() - record.keys()):
        raise ValueError(f"missing sweeps: {sorted(missing)}")
    reference = digests("x86-64", record["x86-64"]["results"])
    for port, run in record.items():
        if digests(port, run["results"]) != reference:
            raise ValueError(f"{port} differs from the x86-64 scalar core")
        changed = direct = False
        for row in run["controls"]:
            name, wrong, digest = parse_row(port, row)
            if digest != reference[name]:
                changed = True
            elif wrong:
                direct = True
            else:
                raise ValueError(f"{port}: a planted error went unnoticed")
        if not changed:
            raise ValueError(f"{port}: no planted error changed a digest")
        if port == "neon" and not direct:
            raise ValueError("neon: no vector error caught with a clean scalar digest")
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
        yield {name: item for name, item in record.items() if name != port}
        rows = run["results"]
        if " wrong=" in rows[0]:
            wrong_shape = rows[0].replace(" wrong=0", "")
            failed = rows[0].replace(" wrong=0", " wrong=1")
            yield record | {port: run | {"results": [failed, *rows[1:]]}}
        else:
            wrong_shape = rows[0].replace(" scalar=", " wrong=0 scalar=")
        last = "0" if rows[0][-1] != "0" else "1"
        for change in (
            {"results": [wrong_shape, *rows[1:]]},
            {"results": rows[1:]},
            {"results": [rows[0][:-1] + last, *rows[1:]]},
            {"results": [rows[0].replace("=4294967296", "=4294967295"), *rows[1:]]},
            {"controls": rows[:1]},
            {"controls": []},
            *({"sources": run["sources"] | {p: "0" * 64}} for p in SOURCES[port]),
        ):
            yield record | {port: run | change}
    # A scalar fault can trip both comparisons. Keep only these faults to
    # show that they cannot stand in for an independent vector control.
    neon = record["neon"]
    reference = digests("x86-64", record["x86-64"]["results"])
    scalar = []
    for row in neon["controls"]:
        name, _, digest = parse_row("neon", row)
        if digest != reference[name]:
            scalar.append(row)
    yield record | {"neon": neon | {"controls": scalar}}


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
        if port not in SOURCES:
            parser.error(f"unknown port: {port}")
        record[port] = {
            "date": datetime.now(UTC).date().isoformat(),
            "compiler": compiler,
            "device": device,
            "sources": {p: sha(p) for p in SOURCES[port]},
            "controls": Path(controls).read_text().splitlines(),
            "results": Path(log).read_text().splitlines(),
        }
        verify(record, complete=False)
        RECORD.write_text(json.dumps(record, indent=1) + "\n")
        return
    verify(record)
    if not all(map(rejects, corrupted(record))):
        raise SystemExit("the reader accepted a corrupt record")
    for port, run in record.items():
        print(f"{port}: {len(run['results'])} functions on {run['device']}")


if __name__ == "__main__":
    main()
