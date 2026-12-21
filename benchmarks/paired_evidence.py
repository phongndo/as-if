"""Shared checks for paired sessions on the pinned Zen 5 host.

Callers supply a frozen study design, the schedule in execution order
and a function mapping each fixture to its input and output digests.
"""

import csv
import json
import math
from datetime import datetime

import record
from record import digest, require
from trial import activity

# Ryzen 9 9950X, stepping 0, microcode 0xb404035 and the full CPU flag list.
HARDWARE = "4e2101bda7719145f830993c45495d8e7160af5e07f878154cdb56ab377dcc71"


def checksum(value):
    return digest(json.dumps(value, sort_keys=True).encode())


def environment(plan, m, driver, fields):
    expected = {
        "command": [driver, *plan.options.split()],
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
    expected.update(fields)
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


def check_run(name, stats, digests, case, n, seed):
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


def study(plan, files, driver, schedule, digests, **fields):
    """Check the experiment design before the more expensive bootstrap replay."""
    require("manifest.json" in files, "missing manifest")
    m = json.loads(files["manifest.json"], object_pairs_hook=record.unique_fields)
    environment(plan, m, driver, fields)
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
        check_run(name, stats, digests, *args)
        elapsed, losses, ties = observations(
            name, files[name + ".csv"], stats["repetitions"]
        )
        counts[name] = losses, ties
        total += elapsed
    require(total < m["activity"]["elapsed_ns"], "timers exceed session duration")
    return runs, counts
