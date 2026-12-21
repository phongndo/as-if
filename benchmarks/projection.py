"""Replay the T4 projection pilot. Per-launch results were checked on
the host against the dense reference, not individually saved. Verify
the timing-file digest, independent answer commitments and trial design
before comparing equal-contract methods. SGEMM times are separate.
"""

import csv
import hashlib
import io
import math
import statistics
import struct
from pathlib import Path

from pairs import bootstrap

ROOT = Path(__file__).resolve().parents[1]
RAW = ROOT / "benchmarks/evidence/projection/t4.csv"
LOG = ROOT / "tests/colab/evidence/t4-projection.txt"
ANSWERS = ROOT / "tests/inference/qwen/evidence"
SEEDS = (4173, 28144, 63019)
BATCH = (1, 16)
NAMES = ("dense", "dp4a", "integer", "sgemm")
FIELDS = [
    "queries",
    "seed",
    "block",
    "order",
    "method",
    "device_ms",
    "submit_ms",
    "sync_ms",
    "read_verify_ms",
]


def require(p, context):
    if not p:
        raise ValueError(context)


def read_times(data):
    table = csv.reader(io.StringIO(data.decode("ascii")))
    require(next(table, None) == FIELDS, "CSV header")
    times = {}
    for q in BATCH:
        for seed in SEEDS:
            for block in range(-2, 30):
                sample = {}
                for order in range(len(NAMES)):
                    row = next(table, [])
                    require(len(row) == len(FIELDS), "missing or malformed trial")
                    require(
                        list(map(int, row[:4])) == [q, seed, block, order],
                        "trial order",
                    )
                    method = row[4]
                    require(method in NAMES and method not in sample, "method set")
                    values = list(map(float, row[5:]))
                    require(all(math.isfinite(v) and v > 0 for v in values), "bad time")
                    sample[method] = values
                if block >= 0:
                    times[q, seed, block] = sample
    require(next(table, None) is None, "extra rows")
    return times


def commitments(data):
    lines = LOG.read_text().splitlines()
    require(lines[-1] == "ASIF END projection.py", "transcript")
    stamp = f"file times {len(data)} {hashlib.sha256(data).hexdigest()}"
    require(lines.count(stamp) == 1, "invalid timing digest")
    summary = (ANSWERS / "projection.txt").read_text().splitlines()
    for name in ("fp1", "fp16", "values"):
        link = [s[5:] for s in summary if s.startswith(f"blob {name} ")]
        require(len(link) == 1 and lines.count("file " + link[0]) == 1, name)
    results = [
        s.split()
        for s in (ANSWERS / "screen.txt").read_text().splitlines()
        if s.startswith("decision ")
    ]
    require(len(results) == 16, "decision count")
    digest = hashlib.sha256()
    for i, (_, _, _, winner, _, score) in enumerate(results, 1):
        digest.update(
            struct.pack("<I", int(winner))
            + int(score).to_bytes(16, "little", signed=True)
        )
        if i in BATCH:
            require(
                summary.count(f"decision_hash {i} {digest.hexdigest()}") == 1,
                "decision hash",
            )
            start = lines.index(f"approved 151936 {i}")
            require(
                lines[start + 1 : start + 4] == [f"measured {i} {s}" for s in SEEDS],
                "launch validation",
            )


def report(data):
    commitments(data)
    rows = read_times(data)
    print("medians (ms)", *NAMES, "separate host sync (ms)", *NAMES)
    for q in BATCH:
        for s in SEEDS:
            group = [rows[q, s, i] for i in range(30)]
            medians = [
                statistics.median(r[name][field] for r in group)
                for field in (0, 2)
                for name in NAMES
            ]
            print("batch", q, s, *(f"{m:.5f}" for m in medians))
            for a, b in (("dp4a", "integer"), ("dense", "integer"), ("dense", "dp4a")):
                stats = bootstrap([r[a][0] / r[b][0] for r in group])
                print(
                    "ratio",
                    q,
                    s,
                    a,
                    b,
                    *(
                        f"{x:.5f}"
                        for x in (stats["median_speedup"], *stats["bootstrap_95"])
                    ),
                )


if __name__ == "__main__":
    report(RAW.read_bytes())
