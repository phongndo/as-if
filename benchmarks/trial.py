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
import time
from pathlib import Path
from typing import Any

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


def activity(delta, cpu, sibling):
    ticks = delta[f"cpu{cpu}"][0]
    if ticks <= 0:
        raise ValueError("no accounting ticks")
    other = [busy for k, (_, busy) in delta.items() if k != f"cpu{cpu}"]
    return {
        "ticks": ticks,
        "foreign": sum(other) / ticks,
        "peak": max(other, default=0) / ticks,
        "sibling": delta.get(f"cpu{sibling}", [0, 0])[1] / ticks,
    }


def team_activity(delta, cpus, siblings):
    """Keep the same absolute off-team budget as for one measuring CPU.

    The primary supplies the tick denominator; any worker's SMT sibling
    can exclude the trial. Include controller work in the foreign load.
    """
    if (
        not cpus
        or len(cpus) != len(siblings)
        or any(type(n) is not int or n < 0 for n in [*cpus, *siblings])
        or len(set(cpus + siblings)) != 2 * len(cpus)
        or any(f"cpu{n}" not in delta for n in [*cpus, *siblings])
    ):
        raise ValueError("missing or overlapping CPU observations")
    if any(
        type(t) is not int or type(b) is not int or not 0 <= b <= t
        for t, b in delta.values()
    ):
        raise ValueError("bad CPU tick counts")
    ticks = delta[f"cpu{cpus[0]}"][0]
    if ticks <= 0:
        raise ValueError("no accounting ticks")
    team = {f"cpu{n}" for n in cpus}
    other = [busy for k, (_, busy) in delta.items() if k not in team]
    loads = [delta[f"cpu{n}"][1] / ticks for n in siblings]
    return {
        "ticks": ticks,
        "foreign": sum(other) / ticks,
        "peak": max(other) / ticks,
        "sibling": max(loads),
        "siblings": loads,
        "ticks_by_cpu": delta,
    }


def difference(after, before):
    return {k: [a - b for a, b in zip(v, before[k])] for k, v in after.items()}


def scheduler():
    # Second field: time runnable but off CPU. This can reveal a job
    # competing for the pinned logical CPU itself, invisible to activity().
    return time.monotonic_ns(), int(
        Path("/proc/thread-self/schedstat").read_text().split()[1]
    )


def wait_time(after, before):
    return {"elapsed_ns": after[0] - before[0], "wait_ns": after[1] - before[1]}


def wait_ok(load):
    return load["elapsed_ns"] > 0 and 0 <= 100 * load["wait_ns"] <= load["elapsed_ns"]


def image(path):
    symbols = command("llvm-nm", "-S", "--defined-only", str(path))
    # Keep just the relevant text sizes for multi-megabyte runtime libraries.
    if len(symbols) > 32768:
        symbols = "\n".join(s for s in symbols.splitlines() if "fp32_to_bf16" in s)
    return {"sha256": digest(path.read_bytes()), "text": symbols}


class Buffer:
    """Owned storage with explicit offset from a cache-line boundary."""

    def __init__(self, size, offset=0):
        self.buf = ct.create_string_buffer(size + 63 + offset)
        start = (-ct.addressof(self.buf) % 64) + offset
        self.ptr = ct.c_void_p(ct.addressof(self.buf) + start)
        self.view = memoryview(self.buf).cast("B")[start : start + size]

    def clear(self, value):
        ct.memset(self.ptr, value, len(self.view))


def utc_second(ns: int) -> str:
    """Convert the sampled clock. An implicit gmtime() can lag time_ns()."""
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(ns // 10**9))


class Session:
    def __init__(
        self, out, cpu, libraries, exploratory, *, controller_cpu=None, team_cpus=None
    ):
        # With an out-of-process timer, the controller may run on a
        # separate core. Its activity still counts against the host limits.
        os.sched_setaffinity(0, {cpu if controller_cpu is None else controller_cpu})
        self.out = Path(out)
        self.out.mkdir(parents=True, exist_ok=False)
        self.cpu, self.exploratory = cpu, exploratory
        self.metadata: dict[str, Any] = {
            "command": sys.argv,
            "exploratory": exploratory,
            "revision": command(
                "jj", "log", "-r", "@-", "--no-graph", "-T", "commit_id"
            ),
            "changes": command("jj", "diff", "--summary"),
            "utc_start": utc_second(time.time_ns()),
            "clang": command("clang", "--version").splitlines()[0],
            "kernel": platform.release(),
            "cpu": cpu,
            "hardware": {
                key.strip(): value.strip()
                for line in Path("/proc/cpuinfo")
                .read_text()
                .split("\n\n")[0]
                .splitlines()
                for key, value in [line.split(":", 1)]
                if key.strip() in ("model name", "stepping", "microcode", "flags")
            },
            "libraries": {str(p): image(p) for p in libraries},
            "runs": {},
            "windows": [],
            "status": "incomplete",
        }
        if not exploratory and self.metadata["changes"]:
            raise ValueError("freeze tracked changes before confirmatory trials")
        root = Path(f"/sys/devices/system/cpu/cpu{cpu}")
        for field in [
            "cpufreq/scaling_governor",
            "cpufreq/scaling_driver",
            "topology/thread_siblings_list",
            "cache/index3/shared_cpu_list",
        ]:
            if (root / field).exists():
                self.metadata[field] = (root / field).read_text().strip()
        siblings = self.metadata.get("topology/thread_siblings_list", str(cpu)).split(
            ","
        )
        self.sibling = next((int(s) for s in siblings if int(s) != cpu), None)
        if controller_cpu is not None:
            if controller_cpu in (cpu, self.sibling):
                raise ValueError("controller must use a different physical core")
            parent = Path(f"/sys/devices/system/cpu/cpu{controller_cpu}")
            self.metadata.update(
                controller_cpu=controller_cpu,
                controller_cache=(parent / "cache/index3/shared_cpu_list")
                .read_text()
                .strip(),
            )
        self.team_cpus = team_cpus
        if team_cpus is not None:
            if not team_cpus or cpu != team_cpus[0] or controller_cpu is None:
                raise ValueError("missing primary worker or controller")
            self.team_siblings = []
            for n in team_cpus:
                path = Path(f"/sys/devices/system/cpu/cpu{n}")
                group = list(
                    map(
                        int,
                        (path / "topology/thread_siblings_list").read_text().split(","),
                    )
                )
                if len(group) != 2 or n not in group:
                    raise ValueError("expected one sibling per worker")
                self.team_siblings.append(next(s for s in group if s != n))
                for field in (
                    "cache/index3/shared_cpu_list",
                    "cpufreq/scaling_governor",
                    "cpufreq/scaling_driver",
                ):
                    if (path / field).read_text().strip() != self.metadata[field]:
                        raise ValueError(f"worker {n} differs in {field}")
            if controller_cpu in team_cpus + self.team_siblings:
                raise ValueError("controller on a team core")
            self.metadata.update(team_cpus=team_cpus, team_siblings=self.team_siblings)
        self.before = self.previous = cpu_times()
        self.metadata["observed_cpus"] = list(self.before)
        if team_cpus is not None:
            team_activity(self.before, team_cpus, self.team_siblings)
        self.start_sched = self.previous_sched = scheduler()
        self.metadata["schedstat"] = "thread-self"
        self.save()

    def save(self):
        # After the last sample keep the exact counters used by finish(),
        # even for a rejected session.
        if "activity" not in self.metadata:
            self.metadata["cpu_ticks_total_busy"] = difference(cpu_times(), self.before)
        (self.out / "manifest.json").write_text(
            json.dumps(self.metadata, indent=2) + "\n", encoding="utf-8"
        )

    def reject(self, why):
        self.metadata.update(status="excluded", reason=why)
        self.save()
        raise RuntimeError(why)

    def load(self, delta):
        if self.team_cpus is not None:
            return team_activity(delta, self.team_cpus, self.team_siblings)
        return activity(delta, self.cpu, self.sibling)

    def monitor(self):
        # Sample outside the timed regions. /proc/stat has coarse tick
        # resolution; also check the cumulative counters on completion.
        if time.monotonic_ns() - self.previous_sched[0] < 500_000_000:
            return
        self._window(cpu_times(), scheduler())

    def _window(self, after, sched):
        # Use the same two timestamps for admission and for the archive.
        # Reading /proc/stat can take a different time on each call.
        if sched[0] - self.previous_sched[0] < 500_000_000:
            return
        load = self.load(difference(after, self.previous))
        load.update(wait_time(sched, self.previous_sched))
        self.previous, self.previous_sched = after, sched
        self.metadata["windows"].append(load)
        if not wait_ok(load):
            self.reject(f"measuring thread contention in window: {load}")
        if load["peak"] > 0.7 or load["foreign"] > 1.25 or load["sibling"] > 0.1:
            self.reject(f"competing CPU activity in window: {load}")

    def finish(self, *, verify=None, record_end_ns=False):
        self.check_pin()
        after, sched = cpu_times(), scheduler()
        counts = difference(after, self.before)
        load = self.load(counts)
        load.update(wait_time(sched, self.start_sched))
        self.metadata.update(activity=load, cpu_ticks_total_busy=counts)
        self._window(after, sched)
        if not self.metadata["runs"]:
            self.reject("no completed comparisons")
        if not wait_ok(load):
            self.reject(f"measuring thread contention over session: {load}")
        if load["foreign"] > 0.5 or load["sibling"] > 0.05:
            self.reject(f"competing CPU activity over session: {load}")
        # Read real time once, after the last monotonic scheduler sample.
        # Keep both representations tied to the same observation.
        end = time.time_ns()
        self.metadata["utc_end"] = utc_second(end)
        if record_end_ns:
            self.metadata["utc_end_ns"] = end
        if verify is not None:
            try:
                verify(self.metadata)
            except ValueError as exc:
                self.reject(str(exc))
        self.metadata["status"] = "complete"
        self.save()

    def check_pin(self):
        if os.sched_getaffinity(0) != {self.metadata.get("controller_cpu", self.cpu)}:
            self.reject("lost CPU pin")

    def pair(
        self,
        label,
        seed,
        workload,
        src_hash,
        expected,
        dst,
        baseline,
        candidate,
        measure,
        *,
        units,
        logical_bytes=None,
    ):
        """measure(name, repetitions) returns *total* time in ns from C."""
        key = f"{label}-{workload}-{baseline}-vs-{candidate}-s{seed}"
        if key in self.metadata["runs"]:
            raise ValueError(f"duplicate configuration {key}")
        names = [baseline, candidate]
        # The other arm has the same expected output. A skipped call
        # could inherit its entire result. Complement *every* byte,
        # including zeros and padding, outside the measured region.
        if not len(expected) or len(dst.view) != len(expected):
            raise ValueError(f"{key} output extent")
        expected = bytes(expected)
        poison = expected.translate(bytes(reversed(range(256))))
        expected_hash = digest(expected)

        def checked(name, reps, phase):
            dst.view[:] = poison
            elapsed = measure(name, reps)
            if type(elapsed) is not int or elapsed <= 0:
                raise ValueError(f"{key} {name} invalid time in {phase}")
            if dst.view != expected:
                i = next(i for i, b in enumerate(dst.view) if b != expected[i])
                raise ValueError(
                    f"{key} {name} at byte {i}: {dst.view[i]} != {expected[i]} in {phase}"
                )
            return elapsed

        for name in names:
            checked(name, 1, "preflight")
        reps = 1
        goal = 150000 if self.exploratory else 500000
        while True:
            fastest = min(checked(n, reps, "calibration") for n in names)
            if fastest >= goal:
                break
            if fastest <= 0 or reps > (1 << 30):
                raise ValueError("invalid calibration")
            reps *= min(64, max(2, int(goal * 1.2 / fastest)))
        for name in names:
            checked(name, reps, "warmup")
        rng = random.Random(f"{seed}:{key}")
        rows: list[dict[str, Any]] = []
        for block in range(9 if self.exploratory else 30):
            self.monitor()
            self.check_pin()
            order = [0, 1]
            rng.shuffle(order)
            times, hashes = [0, 0], ["", ""]
            for side in order:
                times[side] = checked(names[side], reps, f"block {block}")
                hashes[side] = digest(dst.view)
                if hashes[side] != expected_hash:
                    raise ValueError(f"{key} output changed during block {block}")
            rows.append(
                {
                    "block": str(block),
                    "baseline_ns": times[0],
                    "candidate_ns": times[1],
                    "baseline_hash": hashes[0],
                    "candidate_hash": hashes[1],
                    "first": names[order[0]],
                    "repetitions": reps,
                }
            )
        with gzip.open(
            self.out / f"{key}.csv.gz", "wt", newline="", encoding="utf-8"
        ) as f:
            w = csv.DictWriter(f, fieldnames=rows[0].keys())
            w.writeheader()
            w.writerows(rows)
        stats = summarize(rows, draws=100 if self.exploratory else 10000)
        for side in ("baseline", "candidate"):
            med = statistics.median(r[f"{side}_ns"] for r in rows) / reps / units
            stats[f"{side}_ns_per_unit"] = med
            if logical_bytes:
                stats[f"{side}_logical_GB_s"] = logical_bytes / med
        stats.update(
            input_sha256=src_hash,
            output_sha256=expected_hash,
            units=units,
            repetitions=reps,
            seed=seed,
        )
        self.metadata["runs"][key] = stats
        self.save()
        lo, hi = stats["bootstrap_95"]
        print(
            f"{key} {stats['baseline_ns_per_unit']:.5f} → "
            f"{stats['candidate_ns_per_unit']:.5f} ns/unit "
            f"{stats['median_speedup']:.3f}x [{lo:.3f},{hi:.3f}]"
        )
        return stats
