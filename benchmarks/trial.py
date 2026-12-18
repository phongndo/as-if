"""Single-process paired measurements. All hashing and Python work is untimed."""

import csv
import ctypes as ct
import gzip
import hashlib
import json
import os
import platform
import random
import statistics
import subprocess
import sys
from pathlib import Path

from pairs import summarize


def digest(data):
    return hashlib.sha256(data).hexdigest()


def command(*args):
    return subprocess.check_output(args, text=True).strip()


def cpu_times():
    # Exclude the guest/guest_nice fields, already in user/nice.
    counts = {}
    for line in Path("/proc/stat").read_text().splitlines():
        name, *fields = line.split()
        if name.startswith("cpu") and name != "cpu":
            times = list(map(int, fields[:8]))
            counts[name] = [sum(times), sum(times) - times[3] - times[4]]
    return counts


class Buffer:
    """Owned storage with explicit offset from a cache-line boundary."""

    def __init__(self, size, offset=0):
        self.buf = ct.create_string_buffer(size + 63 + offset)
        start = (-ct.addressof(self.buf) % 64) + offset
        self.ptr = ct.c_void_p(ct.addressof(self.buf) + start)
        self.view = memoryview(self.buf).cast("B")[start:start + size]

    def clear(self, value):
        ct.memset(self.ptr, value, len(self.view))


class Session:
    def __init__(self, out, cpu, libraries, exploratory):
        os.sched_setaffinity(0, {cpu})
        self.out = Path(out)
        self.out.mkdir(parents=True, exist_ok=False)
        self.cpu, self.exploratory = cpu, exploratory
        self.metadata = {
            "command": sys.argv,
            "exploratory": exploratory,
            "revision": command("jj", "log", "-r", "@-", "--no-graph", "-T", "commit_id"),
            "changes": command("jj", "diff", "--summary"),
            "clang": command("clang", "--version").splitlines()[0],
            "kernel": platform.release(),
            "cpu": cpu,
            "hardware": {key.strip(): value.strip()
                         for line in Path("/proc/cpuinfo").read_text().split("\n\n")[0].splitlines()
                         for key, value in [line.split(":", 1)]
                         if key.strip() in ("model name", "stepping", "microcode", "flags")},
            "libraries": {str(p): {"sha256": digest(p.read_bytes()),
                                   "text": command("llvm-nm", "-S", "--defined-only", str(p))}
                          for p in libraries},
            "runs": {},
        }
        if not exploratory and self.metadata["changes"]:
            raise ValueError("freeze tracked changes before confirmatory trials")
        root = Path(f"/sys/devices/system/cpu/cpu{cpu}")
        for field in ["cpufreq/scaling_governor", "cpufreq/scaling_driver",
                      "topology/thread_siblings_list", "cache/index3/shared_cpu_list"]:
            if (root / field).exists():
                self.metadata[field] = (root / field).read_text().strip()
        self.before = cpu_times()
        self.save()

    def save(self):
        after = cpu_times()
        self.metadata["cpu_ticks_total_busy"] = {
            k: [a - b for a, b in zip(after[k], self.before[k])] for k in self.before
        }
        (self.out / "manifest.json").write_text(
            json.dumps(self.metadata, indent=2) + "\n", encoding="utf-8")

    def pair(self, label, seed, workload, src_hash, expected, dst, baseline, candidate,
             measure, *, units, logical_bytes=None):
        """measure(name, repetitions) returns *total* time in ns from C."""
        key = f"{label}-{workload}-{baseline}-vs-{candidate}-s{seed}"
        if key in self.metadata["runs"]:
            raise ValueError(f"duplicate configuration {key}")
        names = [baseline, candidate]
        expected_hash = digest(expected)
        for value, name in zip([0x55, 0xaa], names):
            dst.clear(value)
            measure(name, 1)
            if dst.view != expected:
                i = next(i for i, (a, b) in enumerate(zip(dst.view, expected)) if a != b)
                raise ValueError(f"{key} {name} at byte {i}: {dst.view[i]} != {expected[i]}")
        reps = 1
        goal = 150000 if self.exploratory else 500000
        while True:
            fastest = min(measure(n, reps) for n in names)
            if fastest >= goal:
                break
            if fastest <= 0 or reps > (1 << 30):
                raise ValueError("invalid calibration")
            reps *= min(64, max(2, int(goal * 1.2 / fastest)))
        for name in names:
            measure(name, reps)
        rng = random.Random(f"{seed}:{key}")
        rows = []
        for block in range(9 if self.exploratory else 30):
            if os.sched_getaffinity(0) != {self.cpu}:
                raise RuntimeError("lost CPU pin")
            order = [0, 1]
            rng.shuffle(order)
            times, hashes = [0, 0], ["", ""]
            for side in order:
                times[side] = measure(names[side], reps)
                hashes[side] = digest(dst.view)
                if hashes[side] != expected_hash:
                    raise ValueError(f"{key} output changed during block {block}")
            rows.append(dict(block=str(block), baseline_ns=times[0], candidate_ns=times[1],
                             baseline_hash=hashes[0], candidate_hash=hashes[1],
                             first=names[order[0]], repetitions=reps))
        with gzip.open(self.out / f"{key}.csv.gz", "wt", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, fieldnames=rows[0].keys())
            w.writeheader()
            w.writerows(rows)
        stats = summarize(rows, draws=100 if self.exploratory else 10000)
        for side in ("baseline", "candidate"):
            med = statistics.median(r[f"{side}_ns"] for r in rows) / reps / units
            stats[f"{side}_ns_per_unit"] = med
            if logical_bytes:
                stats[f"{side}_logical_GB_s"] = logical_bytes / med
        stats.update(input_sha256=src_hash, output_sha256=expected_hash, units=units,
                     repetitions=reps, seed=seed)
        self.metadata["runs"][key] = stats
        self.save()
        lo, hi = stats["bootstrap_95"]
        print(f"{key} {stats['baseline_ns_per_unit']:.5f} → "
              f"{stats['candidate_ns_per_unit']:.5f} ns/unit "
              f"{stats['median_speedup']:.3f}x [{lo:.3f},{hi:.3f}]", flush=True)
        return stats
