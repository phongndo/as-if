"""Check the archived Arm run of the signed reductions against the x86-64 pins.

    python3 -B tests/kernels/signed_record.py

The archived transcript records the sources, instruction counts and two test runs.
Check the complete record against the experiment and the traces CI requires on
x86-64. This does not rerun the Apple binaries or inspect their instructions.
"""

import hashlib
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from ci_receipts import SIGNED_FUSED, SIGNED_SPLIT

LOG = ROOT / "tests/kernels/signed_arm.txt"
# This is the specific build reported in docs/ordered-sums.md. A different run
# needs its own reviewed provenance and counts, even if its output agrees.
BUILD = [
    "host Apple M4 Max 27.2.1 arm64",
    "Apple clang version 21.0.0 (clang-2100.5.3.3)",
    "Target: arm64-apple-darwin27.2.0",
    "Python 3.15.3",
    (
        "flags -std=c11 -Wall -Wextra -Werror -O3 -fno-fast-math -ffp-contract=off "
        "-fno-lto -fno-math-errno"
    ),
]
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
POLICIES = ["fma=0 fmadd=0 fmsub=0", "fma=3 fmadd=4 fmsub=4"]
CONTROLS = (
    "Ordered sums rejected trace, forced result, decision, NaN and framing mutations"
)


def source_record(path):
    return f"{hashlib.sha256((ROOT / path).read_bytes()).hexdigest()}  {path}"


def verify(log):
    lines = log.splitlines()
    if lines[: len(BUILD)] != BUILD:
        raise ValueError("unexpected Arm build")
    # Compare the whole section. A dictionary would silently discard duplicate
    # paths, including a stale digest followed by the current digest.
    start = len(BUILD)
    end = start + len(SOURCES)
    if sorted(lines[start:end]) != sorted(map(source_record, SOURCES)):
        raise ValueError("check the Arm source list and rerun for changed sources")
    if lines[end : end + len(POLICIES)] != POLICIES:
        raise ValueError("unexpected Arm fused instruction counts")
    results = []
    for trace in (SIGNED_SPLIT, SIGNED_FUSED):
        results.extend([f"Ordered sums portable {trace}", CONTROLS, "rc=0"])
    if lines[end + len(POLICIES) :] != results:
        raise ValueError(
            "expected both Arm traces, mutation results and successful exits"
        )


def main():
    log = LOG.read_text()
    verify(log)
    source = source_record("kernels/ordered_sum.h")
    edits = [
        ("arm64", "x86_64"),
        ("-ffp-contract=off", "-ffp-contract=fast"),
        (source, "0" * 64 + source[64:]),
        (source, "0" * 64 + source[64:] + "\n" + source),
        (POLICIES[0], "fma=0 fmadd=1 fmsub=0"),
        ("fmsub=0", "fmsub=1"),
        ("fmsub=4", "fmsub=0"),
        (POLICIES[0], "fma=0 fmadd=1 fmsub=1\n" + POLICIES[0]),
        (SIGNED_FUSED[-64:], SIGNED_SPLIT[-64:]),
        ("hits=123", "hits=122"),
        (CONTROLS + "\n", ""),
        ("rc=0", "rc=1"),
        ("rc=0", "rc=0\nrc=0"),
    ]
    for old, new in edits:
        if old not in log:
            raise ValueError(f"no {old!r} to edit")
        try:
            verify(log.replace(old, new, 1))
        except ValueError:
            continue
        raise ValueError(f"accepted an edit of {old!r}")
    print(
        "Archived Arm signed sums match both x86-64 traces. "
        f"Rejected {len(edits)} edits of the log."
    )


if __name__ == "__main__":
    main()
