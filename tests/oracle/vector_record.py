"""Tie the exhaustive AVX-512 sweep to the current sources.

The regression rows sample the vector functions, so they can miss an error
confined to a few inputs near a rounding boundary. The archived sweep compares
all 100 functions with the scalar core on every binary32 input. This check
fails when a swept source changes without a new sweep:

    make -s oracle-vector-sweep > build/vector.log
    python3 -B tests/oracle/vector_record.py --write build/vector.log
"""

import argparse
import hashlib
import json
import re
import subprocess
from datetime import UTC, datetime
from pathlib import Path

HERE = Path("tests/oracle")
RECORD = HERE / "evidence/avx512-full.json"
SOURCES = (
    Path("kernels/x86_64/math_core_avx512.h"),
    Path("kernels/x86_64/math_core_cr.h"),
    HERE / "candidate.c",
    HERE / "functions.inc",
    HERE / "vector_sweep.c",
    Path("tests/sweep_threads.h"),
)


def functions():
    return re.findall(
        r"^FUNCTION\((\w+)\)$", (HERE / "functions.inc").read_text(), re.MULTILINE
    )


def hashes():
    return {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in SOURCES}


def expected():
    return [f"{name} inputs={2**32} wrong=0" for name in functions()]


def verify(record):
    if record["results"] != expected():
        raise ValueError("the record is incomplete or reports a difference")
    stale = [
        name for name, sha in hashes().items() if record["sources"].get(name) != sha
    ]
    if stale:
        raise ValueError(f"rerun the exhaustive AVX-512 sweep for {stale}")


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
    print(f"AVX-512 sweep covers {len(results)} functions at the current sources")


if __name__ == "__main__":
    main()
