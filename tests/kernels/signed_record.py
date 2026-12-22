"""Check the archived Arm run of the signed reductions against the x86-64 pins.

    python3 -B tests/kernels/signed_record.py

The log comes from an Apple CPU. It must hold the current sources, a binary without
fused instructions for the split policy and one with them for the fused policy, and the
two trace hashes that CI requires on x86-64.
"""

import hashlib
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from ci import SIGNED_FUSED, SIGNED_SPLIT

LOG = ROOT / "tests/kernels/signed_arm.txt"
SOURCES = {"kernels/ordered_sum.h", "kernels/square_mean.h"} | {
    f"tests/kernels/{f}"
    for f in (
        "ordered_sum.c",
        "mean_io.h",
        "ordered_sum.py",
        "ordered_sum_ref.py",
        "square_mean.py",
    )
}


def verify(log):
    lines = log.splitlines()
    if not re.fullmatch(r"host Apple .+ arm64", lines[0]):
        raise ValueError("not an Arm run")
    found = {
        m[2]: m[1] for x in lines if (m := re.fullmatch(r"([0-9a-f]{64})  (\S+)", x))
    }
    if found.keys() != SOURCES:
        raise ValueError("unexpected list of sources")
    for path, digest in found.items():
        if hashlib.sha256((ROOT / path).read_bytes()).hexdigest() != digest:
            raise ValueError(f"rerun the Arm test for {path}")
    fused = {
        m[1]: int(m[2]) for x in lines if (m := re.match(r"fma=(\d) fmadd=(\d+)", x))
    }
    if fused.keys() != {"0", "3"} or fused["0"] or not fused["3"]:
        raise ValueError("the binaries do not follow their policies")
    rows = [x for x in lines if x.startswith("Ordered sums portable")]
    if rows != [f"Ordered sums portable {x}" for x in (SIGNED_SPLIT, SIGNED_FUSED)]:
        raise ValueError("the Arm traces differ from the x86-64 pins")
    if [x for x in lines if x.startswith("rc=")] != ["rc=0"] * 2:
        raise ValueError("a run failed")


def main():
    log = LOG.read_text()
    verify(log)
    edits = [
        ("arm64", "x86_64"), ("fma=0 fmadd=0", "fma=0 fmadd=1"), ("rc=0", "rc=1"),
        (SIGNED_FUSED[-64:], SIGNED_SPLIT[-64:]), ("hits=123", "hits=122"),
        (hashlib.sha256((ROOT / "kernels/ordered_sum.h").read_bytes()).hexdigest(), "0" * 64),
    ]  # fmt: skip
    for old, new in edits:
        if old not in log:
            raise ValueError(f"no {old!r} to edit")
        try:
            verify(log.replace(old, new, 1))
        except ValueError:
            continue
        raise ValueError(f"accepted an edit of {old!r}")
    print(
        "Signed sums on arm64 gave both x86-64 traces. Six edits of the log rejected."
    )


if __name__ == "__main__":
    main()
