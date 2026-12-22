"""Tie the comparison of all 2^32 words to the current vector kernels.

`make vmath` runs lists and samples, and those have missed real errors. The
archived run compares every kernel with the scalar core on every binary32 input,
NaN bits included. This check fails when a source of that run changes without a
new one:

    make -s vmath-all > build/vmath.log
    python3 -B tests/kernels/vmath/record.py --write build/vmath.log
"""

import argparse
import hashlib
import json
import re
import subprocess
from datetime import UTC, datetime
from pathlib import Path

HERE = Path("tests/kernels/vmath")
KERNELS = Path("kernels/x86_64")
RECORD = Path("tests/oracle/evidence/vmath-full.json")
SOURCES = (
    *(KERNELS / f"vmath_{i}.{end}" for i in ("avx2", "avx512") for end in ("h", "inc")),
    KERNELS / "math_core_cr.h",
    HERE / "check.c",
    HERE / "functions.h",
    HERE / "kernels.h",
    Path("tests/oracle/candidate.c"),
    Path("tests/oracle/functions.inc"),
    Path("tests/sweep_threads.h"),
)


def functions():
    return re.findall(r"^  X\((\w+),", (HERE / "functions.h").read_text(), re.MULTILINE)


def hashes():
    return {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in SOURCES}


def expected():
    return [
        f"{name} {isa} inputs={2**32} wrong=0"
        for isa in ("avx2", "avx512")
        for name in functions()
    ]


def verify(record):
    if record["results"] != expected():
        raise ValueError("the record is incomplete or reports a difference")
    stale = [
        name for name, sha in hashes().items() if record["sources"].get(name) != sha
    ]
    if stale:
        raise ValueError(f"run `make vmath-all` again for {stale}")


def rejects(record):
    try:
        verify(record)
    except ValueError:
        return True
    return False


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--write", type=Path, metavar="LOG")
    log = parser.parse_args().write
    if log:
        clang = subprocess.run(
            ["clang", "--version"], check=True, capture_output=True, text=True
        ).stdout.splitlines()[0]
        [cpu, *_] = re.findall(
            r"^model name\s*: (.*)$", Path("/proc/cpuinfo").read_text(), re.MULTILINE
        )
        record = {
            "date": datetime.now(UTC).date().isoformat(),
            "compiler": clang,
            "cpu": cpu,
            "sources": hashes(),
            "results": log.read_text().splitlines(),
        }
        verify(record)
        RECORD.write_text(json.dumps(record, indent=1) + "\n")
    record = json.loads(RECORD.read_text())
    verify(record)
    results = record["results"]
    corrupt = [
        record | {"results": results[1:]},
        record | {"results": [results[0].replace("wrong=0", "wrong=1"), *results[1:]]},
        *(
            record | {"sources": record["sources"] | {str(name): "0" * 64}}
            for name in SOURCES
        ),
    ]
    if not all(map(rejects, corrupt)):
        raise ValueError("the check accepted a corrupt record")
    print(f"all 2^32 words checked for {len(results)} kernels at the current sources")


if __name__ == "__main__":
    main()
