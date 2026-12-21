"""Replay the retained shared-offset trials without loading the benchmark binaries.

The frozen schedules below are independent of the current benchmark driver.
A replay can check the record and regenerate both byte streams. It cannot
show that those binaries ran or that the reported observations are genuine.
"""

import argparse
from dataclasses import dataclass
from pathlib import Path

import paired_evidence
import record
from record import digest, load, require
from shifted_oracle import digests

ROOT = Path(__file__).with_name("evidence")
SEEDS = (11, 29, 47)
BASE = (("full", 262144), ("tiny", 64), ("panel", 256), ("tile", 4096), ("raw", 259))
EXTENDED = (*BASE, ("pair", 128), ("half", 512), ("chunk", 1024), ("same", 256))
CONTROLS = tuple(case for case in EXTENDED if case[1] not in (512, 1024))


@dataclass(frozen=True)
class Plan:
    revision: str
    archive: str
    artifacts: str
    libraries: str  # Includes the paths, binary digests and llvm-nm listings.
    options: str
    layouts: tuple[str, ...]
    cases: tuple[tuple[str, int], ...]
    pairs: tuple[tuple[str, str], ...]


TRIALS = {
    "shifted": Plan(
        "c8aae40e60983665d1ac00d77d9421f104585547",
        "4ba021f1c8085e39c4e9944208f214f6c292b4d3c34972fe21b76213e22c3dbd",
        "9730af38ed72969efc0b38069b95def981e8c5fc2f91be2262c50c985c5b9f84",
        "fce67c1eca9f224ec53a5c683c9ce21d2d5491f32d75083dd0f6f3e949e56bd0",
        "--cpu 14 --out .local/lead/shifted-z-1",
        ("bench-shift", "bench-shift-alt"),
        BASE,
        (
            ("offsets", "queries"),
            ("offsets", "keys"),
            ("offsets", "search"),
            ("offsets", "permute"),
            ("offsets", "reuse"),
            ("queries", "permute"),
        ),
    ),
    "shifted-network": Plan(
        "ffa42dd417e77fd8d3f812028b583ed4698ad5c5",
        "1c8d65a0350982594778508a33235409f27e950558d0e023dcb3a0e06e58fae6",
        "0aeda730deb9d7ae8e9b9b908f1e3e606afb171c80f0e761c3b760c3c0432f4a",
        "cb38d39b3b49a4a61622454a2a54356b439a06b402783b804fc74b5d34ac7c64",
        "--network --cpu 14 --out .local/lead/shifted-z-2",
        ("bench-network", "bench-network-alt"),
        EXTENDED,
        (
            ("offsets", "permute"),
            ("offsets", "network"),
            ("offsets", "ordered"),
            ("network", "ordered"),
            ("permute", "ordered"),
        ),
    ),
    "shifted-compilers": Plan(
        "83a4774660065a794a31f37f00ce099acbcdb674",
        "1d68494fd86111d8ffaab4a9928eb891c94a6e7f9780ed23816eef605a931187",
        "092f3832abeff8932f45910d918724831aa4263f9d31c0b7ae2535c5f4fc1316",
        "8462ea326716a0965ec5f138482aa0e897e85494a87afc35d49aa18bc11b8f18",
        "--compilers --cpu 14 --out .local/lead/shifted-z-3",
        (
            "bench-rank-clang",
            "bench-rank-clang-alt",
            "bench-rank-gcc",
            "bench-rank-gcc-alt",
        ),
        CONTROLS,
        (
            ("offsets", "ordered"),
            ("lanes", "ordered"),
            ("packmask", "ordered"),
            ("twoheap", "ordered"),
            ("plain", "ordered"),
            ("offsets", "packmask"),
        ),
    ),
    "shifted-levels": Plan(
        "d7f222a51a4335b19c45adbf47e0bdeab5e7dc48",
        "6d3ca84e8ffdd55fbf74941a21260f6942b215c826fbc9cdc93ae9a3f2361c20",
        "4fb87cb6a3738fc1d785ee12345962f265da1edd11ecbbaf6d9d42c604046c44",
        "5711076f91b3e0c3f0a13561348e2a49c4182fddd80a7b6bf6014289cb1edb7f",
        "--levels --cpu 14 --out .local/lead/shifted-z-4b",
        (
            "bench-levels-clang",
            "bench-levels-clang-alt",
            "bench-levels-gcc",
            "bench-levels-gcc-alt",
        ),
        CONTROLS,
        (
            ("ordered", "shuffled"),
            ("twoheap", "direct"),
            ("direct", "shuffled"),
            ("shuffled", "pivots"),
            ("shuffled", "upper"),
            ("direct", "pivots"),
            ("direct", "upper"),
        ),
    ),
}


def schedule(plan):
    for layout in plan.layouts:
        for case, n in plan.cases:
            for seed in SEEDS:
                for before, after in plan.pairs:
                    yield (
                        f"{layout}-{case}-{before}-vs-{after}-s{seed}",
                        (case, n, seed),
                    )


def study(plan, files):
    return paired_evidence.study(
        plan, files, "benchmarks/shifted.py", schedule, digests
    )


def replay(plan, files):
    runs, counts = study(plan, files)
    # Verify the host limits, randomized order and both hashes in every pair.
    # Recompute normalized medians and all 10,000-draw intervals.
    record.validate(files)
    return runs, counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show", action="store_true", help="show each seed and layout")
    args = parser.parse_args()
    paths = {ROOT / f"{key}.tar.gz": plan for key, plan in TRIALS.items()}
    require(set(ROOT.glob("shifted*.tar.gz")) == paths.keys(), "shifted archive set")
    if args.show:
        print(
            "comparison\tbaseline ns/query\tcandidate ns/query\tspeedup"
            "\tlow\thigh\tcandidate losses\tties"
        )
    comparisons = 0
    for path, plan in paths.items():
        require(
            digest(path.read_bytes()) == plan.archive, f"[{path.name}] archive digest"
        )
        runs, counts = replay(plan, load(path))
        comparisons += len(runs)
        if args.show:
            for name, row in runs.items():
                print(
                    name,
                    row["baseline_ns_per_unit"],
                    row["candidate_ns_per_unit"],
                    row["median_speedup"],
                    *row["bootstrap_95"],
                    *counts[name],
                    sep="\t",
                )
    require(comparisons == 1542, "shifted comparison count")
    print(
        f"Verified {comparisons * 30:,} paired blocks in {comparisons} comparisons "
        f"across {len(paths)} shifted archives"
    )


if __name__ == "__main__":
    main()
