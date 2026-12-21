"""Replay the retained shared-offset trials without loading the benchmark binaries.

The frozen schedules below are independent of the current benchmark driver.
A replay can check the record and regenerate both byte streams. It cannot
show that those binaries ran or that the reported observations are genuine.
"""

import argparse
import csv
import json
import math
from dataclasses import dataclass
from datetime import datetime
from pathlib import Path

import record
from record import digest, load, require
from shifted_oracle import digests
from trial import activity

ROOT = Path(__file__).with_name("evidence")
SEEDS = (11, 29, 47)
BASE = (("full", 262144), ("tiny", 64), ("panel", 256), ("tile", 4096), ("raw", 259))
EXTENDED = (*BASE, ("pair", 128), ("half", 512), ("chunk", 1024), ("same", 256))
CONTROLS = tuple(case for case in EXTENDED if case[1] not in (512, 1024))
# Ryzen 9 9950X, stepping 0, microcode 0xb404035 and the full CPU flag list.
HARDWARE = "4e2101bda7719145f830993c45495d8e7160af5e07f878154cdb56ab377dcc71"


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


def checksum(value):
    return digest(json.dumps(value, sort_keys=True).encode())


def environment(plan, m):
    expected = {
        "command": ["benchmarks/shifted.py", *plan.options.split()],
        "revision": plan.revision,
        "status": "complete",
        "changes": "",
        "exploratory": False,
        "clang": "clang version 23.1.5",
        "kernel": "6.18.67",
        "cpu": 14,
        "topology/thread_siblings_list": "14,30",
        "cache/index3/shared_cpu_list": "8-15,24-31",
        "cpufreq/scaling_governor": "performance",
        "cpufreq/scaling_driver": "amd-pstate-epp",
        "schedstat": "thread-self",
    }
    if any("-gcc" in name for name in plan.layouts):
        expected["gcc"] = "gcc (GCC) 16.2.0"
    fields = {
        "hardware",
        "libraries",
        "artifacts",
        "utc_start",
        "utc_end",
        "windows",
        "activity",
        "cpu_ticks_total_busy",
        "runs",
    }
    require(
        isinstance(m, dict) and m.keys() == expected.keys() | fields, "manifest fields"
    )
    for key, value in expected.items():
        require(type(m[key]) is type(value) and m[key] == value, f"unexpected {key}")
    require(checksum(m["hardware"]) == HARDWARE, "hardware or microcode")
    require(checksum(m["artifacts"]) == plan.artifacts, "artifact hashes")
    require(
        checksum(m["libraries"]) == plan.libraries
        and list(m["libraries"]) == [f"build/{layout}.so" for layout in plan.layouts],
        "library hashes, layouts or symbols",
    )


def plausible_ticks(ticks, elapsed_ns):
    # Linux /proc/stat uses 100 ticks/s on this host, with eight individually
    # rounded counters per CPU. This is a consistency check on the saved data.
    return 0 < ticks and abs(ticks * 10_000_000 - elapsed_ns) <= 80_000_000


def counters(m):
    """Check the disjoint monitored windows against both cumulative samples."""
    total, windows = m["activity"], m["windows"]
    require(isinstance(windows, list) and windows, "missing activity windows")
    ratios = ("foreign", "peak", "sibling")
    for w in [*windows, total]:
        require(
            isinstance(w, dict)
            and w.keys() == {"ticks", "elapsed_ns", "wait_ns", *ratios}
            and all(type(w[k]) is int for k in ("ticks", "elapsed_ns", "wait_ns"))
            and 500_000_000 <= w["elapsed_ns"] < 2**63
            and plausible_ticks(w["ticks"], w["elapsed_ns"])
            and all(type(w[k]) is float for k in ratios)
            and 0 <= w["sibling"] <= w["peak"] <= w["foreign"] <= 1.25
            and all(round(w[k] * w["ticks"]) / w["ticks"] == w[k] for k in ratios),
            "invalid activity counters",
        )
    dt, dw = (total[k] - sum(w[k] for w in windows) for k in ("elapsed_ns", "wait_ns"))
    require(0 <= dw <= dt < 500_000_000, "inconsistent scheduler windows")
    require(all(isinstance(m[k], str) for k in ("utc_start", "utc_end")), "UTC fields")
    start, end = (
        datetime.strptime(m[k], "%Y-%m-%dT%H:%M:%SZ") for k in ("utc_start", "utc_end")
    )
    require(
        abs((end - start).total_seconds() - total["elapsed_ns"] / 1e9) < 1,
        "session duration",
    )
    counts = m["cpu_ticks_total_busy"]
    require(
        isinstance(counts, dict) and counts.keys() == {f"cpu{i}" for i in range(32)},
        "missing CPU counters",
    )
    for pair in counts.values():
        require(
            isinstance(pair, list)
            and len(pair) == 2
            and all(type(v) is int for v in pair)
            and 0 <= pair[1] <= pair[0]
            and plausible_ticks(pair[0], total["elapsed_ns"]),
            "invalid CPU ticks",
        )
    # Session.save resamples after finish. In these archives the aggregate
    # counters agree exactly, even though a future save could see more ticks.
    require(
        all(total[k] == v for k, v in activity(counts, 14, 30).items()),
        "inconsistent cumulative CPU activity",
    )

    def ticks(w, key):
        return round(w[key] * w["ticks"])

    # Foreign and sibling loads are additive. Different CPUs can account
    # for each peak, so their maxima only give bounds on the overall peak.
    foreign, sibling = (
        ticks(total, k) - sum(ticks(w, k) for w in windows)
        for k in ("foreign", "sibling")
    )
    peaks = [ticks(w, "peak") for w in windows]
    require(
        sum(w["ticks"] for w in windows) <= total["ticks"]
        and 0 <= sibling <= foreign
        and max(peaks) <= ticks(total, "peak") <= sum(peaks) + foreign,
        "inconsistent CPU windows",
    )


def schedule(plan):
    for layout in plan.layouts:
        for case, n in plan.cases:
            for seed in SEEDS:
                for before, after in plan.pairs:
                    yield (
                        f"{layout}-{case}-{before}-vs-{after}-s{seed}",
                        (case, n, seed),
                    )


def check_run(name, stats, case, n, seed):
    times = ("baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup")
    require(
        isinstance(stats, dict)
        and stats.keys()
        == {
            "seed",
            "units",
            "blocks",
            "repetitions",
            "input_sha256",
            "output_sha256",
            "bootstrap_95",
            *times,
        },
        f"[{name}] statistics fields",
    )
    for k, v in (("seed", seed), ("units", n), ("blocks", 30)):
        require(type(stats[k]) is int and stats[k] == v, f"[{name}] {k}")
    # Calibration can multiply at most 2^30 repetitions by a final 64.
    reps = stats["repetitions"]
    require(type(reps) is int and 0 < reps <= 2**36, f"[{name}] repetitions")
    interval = stats["bootstrap_95"]
    require(
        isinstance(interval, list)
        and len(interval) == 2
        and all(
            type(x) is float and math.isfinite(x) and x > 0
            for x in [*interval, *(stats[k] for k in times)]
        )
        and interval[0] <= interval[1],
        f"[{name}] invalid statistics",
    )
    source, result = digests(n, seed, case)
    require(stats["input_sha256"] == source, f"[{name}] oracle input")
    require(stats["output_sha256"] == result, f"[{name}] oracle output")


HEADER = "block,baseline_ns,candidate_ns,baseline_hash,candidate_hash,first,repetitions"


def observations(name, data, reps):
    """Check the fields DictReader and int would otherwise silently coerce."""
    reader = csv.reader(data.decode("ascii").splitlines())
    require(next(reader, None) == HEADER.split(","), f"[{name}] CSV header")
    rows = list(reader)
    require(len(rows) == 30, f"[{name}] block count")
    elapsed = losses = ties = 0
    for i, row in enumerate(rows):
        require(
            len(row) == 7
            and row[0] == str(i)
            and row[-1] == str(reps)
            and all(t.isdecimal() and len(t) <= 20 and t[0] != "0" for t in row[1:3]),
            f"[{name}] malformed block {i}",
        )
        before, after = map(int, row[1:3])
        elapsed += before + after
        losses += after > before
        ties += after == before
    return elapsed, losses, ties


def study(plan, files):
    """Check the experiment design before the more expensive bootstrap replay."""
    require("manifest.json" in files, "missing manifest")
    m = json.loads(files["manifest.json"], object_pairs_hook=record.unique_fields)
    environment(plan, m)
    counters(m)
    expected = dict(schedule(plan))
    runs = m["runs"]
    require(
        isinstance(runs, dict) and runs.keys() == expected.keys(),
        "missing or extra comparisons",
    )
    require(list(runs) == list(expected), "comparison order")
    require(
        set(files) == {"manifest.json", *(f"{key}.csv" for key in runs)}, "CSV coverage"
    )
    total = 0
    counts = {}
    for name, args in expected.items():
        stats = runs[name]
        check_run(name, stats, *args)
        elapsed, losses, ties = observations(
            name, files[name + ".csv"], stats["repetitions"]
        )
        counts[name] = losses, ties
        total += elapsed
    require(total < m["activity"]["elapsed_ns"], "timers exceed session duration")
    return runs, counts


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
