"""Single-thread trials on z with one shared final sample in Session.finish."""

import ast
import math
import os
import platform
import re
import time
from collections import Counter
from pathlib import Path

import paired_evidence as paired
from parts import HOST
from record import require
from trial import Session, activity, command, difference, wait_ok

CPUS = (11, 14)
LLVM = "clang version 23.1.5"
TRIES = 20
HOST_FAILURES = (*HOST, "CPU tick discrepancy")
TICK_NS = 10_000_000
SLACK_NS = 8 * TICK_NS


def _busy(load):
    """Recover sibling, peak and the sum over the other 30 foreign CPUs."""
    sibling, peak, foreign = (
        round(load[k] * load["ticks"]) for k in ("sibling", "peak", "foreign")
    )
    # If the sibling did not supply the peak, a distinct CPU did.
    others = foreign - sibling
    require(
        peak * TICK_NS <= load["elapsed_ns"] + SLACK_NS
        and 0 <= sibling <= peak
        and (peak if peak > sibling else 0) <= others <= 30 * peak,
        "inconsistent sibling, peak and foreign ticks",
    )
    return sibling, peak, others


def counters(m):
    """Recompute every window from its own per-CPU total and busy ticks.

    Use after the trial host limits. The pinned paired reader names CPU 14
    and its sibling 30. Swap the labels of both pairs in a private copy.
    """
    cpu, counts = m["cpu"], m["cpu_ticks_total_busy"]
    require(type(cpu) is int and 0 <= cpu < 16, "expected primary CPU on z")
    require(
        isinstance(counts, dict) and counts.keys() == {f"cpu{i}" for i in range(32)},
        "missing CPU counters",
    )
    named = counts.copy()
    for i in (0, 16):
        a, b = f"cpu{cpu + i}", f"cpu{14 + i}"
        named[a], named[b] = counts[b], counts[a]
    paired.counters(m | {"cpu_ticks_total_busy": named})

    windows, deltas = m["windows"], m.get("window_cpu_ticks")
    require(
        isinstance(deltas, list) and len(deltas) == len(windows),
        "missing or extra CPU counter windows",
    )
    tail = counts
    for w, delta in zip(windows, deltas, strict=True):
        require(
            isinstance(delta, dict)
            and delta.keys() == counts.keys()
            and all(
                isinstance(pair, list)
                and len(pair) == 2
                and type(pair[0]) is type(pair[1]) is int
                and 0 <= pair[1] <= pair[0]
                and paired.plausible_ticks(pair[0], w["elapsed_ns"])
                for pair in delta.values()
            ),
            "invalid per-CPU window ticks",
        )
        require(
            all(w[k] == v for k, v in activity(delta, cpu, cpu + 16).items()),
            "activity differs from per-CPU window ticks",
        )
        tail = difference(tail, delta)

    # The last window at finish() shares the session's ending samples.
    # Otherwise there is a shorter tail, which can round to zero ticks.
    gap = m["activity"]["elapsed_ns"] - sum(w["elapsed_ns"] for w in windows)
    require(
        all(
            0 <= busy <= ticks
            and abs(ticks * TICK_NS - gap) <= (SLACK_NS if gap else 0)
            for ticks, busy in tail.values()
        ),
        "per-CPU ticks outside uncovered interval",
    )


def reason(s):
    """Recheck recorded host decisions. A prefix alone cannot justify a retry."""
    if not isinstance(s, str) or len(s) > 512:
        return False
    tick = re.fullmatch(
        r"CPU tick discrepancy cpu(0|[1-9][0-9]?) (0|[1-9][0-9]*) ([1-9][0-9]*)", s
    )
    if tick:
        cpu, ticks, ns = map(int, tick.groups())
        return (
            cpu < 32
            and 500_000_000 <= ns < 2**63
            and ticks < 2**63
            and not paired.plausible_ticks(ticks, ns)
        )
    label, sep, sample = s.partition(": ")
    if not sep or label not in {
        f"{name} {span}" for name in HOST for span in ("in window", "over session")
    }:
        return False
    try:
        load = ast.literal_eval(sample)
    except (ValueError, SyntaxError):
        return False
    integers = ("ticks", "elapsed_ns", "wait_ns")
    ratios = ("sibling", "peak", "foreign")
    if not (
        isinstance(load, dict)
        and str(load) == sample
        and load.keys() == {*integers, *ratios}
        and all(type(load[k]) is int for k in integers)
        and all(type(load[k]) is float and math.isfinite(load[k]) for k in ratios)
    ):
        return False
    ticks, ns = load["ticks"], load["elapsed_ns"]
    if not (
        500_000_000 <= ns < 2**63
        and 0 <= load["wait_ns"] <= ns
        and paired.plausible_ticks(ticks, ns)
        and 0 <= load["sibling"] <= load["peak"] <= load["foreign"]
        and load["foreign"] <= 31 * ((ns + SLACK_NS) // TICK_NS) / ticks
        and all(round(load[k] * ticks) / ticks == load[k] for k in ratios)
    ):
        return False
    try:
        _busy(load)
    except ValueError:
        return False
    if label.startswith("measuring"):
        return not wait_ok(load)
    if not wait_ok(load):
        return False
    if label.endswith("in window"):
        return load["peak"] > 0.7 or load["foreign"] > 1.25 or load["sibling"] > 0.1
    return load["foreign"] > 0.5 or load["sibling"] > 0.05


class CheckedSession(Session):
    """Retain the exact deltas used by trial and refuse malformed diagnostics."""

    _record_window = False

    def _window(self, after, sched):
        # trial calls load only when it emits a window. The cumulative
        # load at finish is outside this scope and already recorded.
        self._record_window = True
        try:
            super()._window(after, sched)
        finally:
            self._record_window = False

    def load(self, delta):
        summary = super().load(delta)
        if self._record_window:
            self.metadata["window_cpu_ticks"].append(delta)
        return summary

    def reject(self, why):
        if why.startswith(HOST_FAILURES) and not reason(why):
            why = f"invalid host exclusion: {why}"
        super().reject(why)


def machine_fields(cpu):
    require(type(cpu) is int and cpu in CPUS, "study CPU")
    return {
        "clang": LLVM,
        "kernel": "6.18.67",
        "cpu": cpu,
        "topology/thread_siblings_list": f"{cpu},{cpu + 16}",
        "cache/index3/shared_cpu_list": "8-15,24-31",
        "cpufreq/scaling_governor": "performance",
        "cpufreq/scaling_driver": "amd-pstate-epp",
        "schedstat": "thread-self",
        "observed_cpus": [f"cpu{i}" for i in range(32)],
    }


def budget(m, spent):
    """Cross-check sequential RAW batches against three independent readings.

    The measuring thread can wait on the run queue inside a batch. Busy
    ticks include other threads on the same core. Use both as upper bounds,
    with the same eight-tick allowance as the archived wall check.
    """
    start, thread = m["utc_start_ns"], m["thread_cpu_ns"]
    wall, wait = (m["activity"][k] for k in ("elapsed_ns", "wait_ns"))
    busy = m["cpu_ticks_total_busy"][f"cpu{m['cpu']}"][1]
    slack = SLACK_NS
    require(
        type(start) is int
        and 0 < start < 2**63
        and time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(start // 10**9))
        == m["utc_start"],
        "inconsistent start time",
    )
    # Session.finish reads UTC after the final scheduler sample. Permit a
    # second boundary during those checks, never a timestamp before the
    # projected ending second. Keep the existing eight-tick clock allowance.
    stop = start + wall
    require(
        m["utc_end"]
        in {
            time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(ns // 10**9))
            for ns in (stop, stop + slack)
        },
        "inconsistent end time",
    )
    if "utc_end_ns" in m:
        # The linked filter driver now retains the exact final UTC read.
        # Check it in addition to the original second-resolution test.
        end = m["utc_end_ns"]
        require(
            type(end) is int
            and stop <= end <= stop + slack
            and time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(end // 10**9))
            == m["utc_end"],
            "inconsistent end nanoseconds",
        )
    require(
        type(thread) is int
        and 0 < thread <= min(wall, busy * TICK_NS) + slack
        and 0 < spent < wall
        and spent <= thread + wait + slack,
        "batch or thread clocks exceed part budget",
    )
    return start, stop


def check_machine(cpu):
    """Fail before native code if the pinned CPU or loader environment changed."""
    require(not (os.getenv("LD_PRELOAD") or os.getenv("LD_AUDIT")), "loader overrides")
    require(os.sysconf("SC_CLK_TCK") == 100, "unexpected accounting rate")
    root = Path(f"/sys/devices/system/cpu/cpu{cpu}")
    expected = machine_fields(cpu)
    for name, value in expected.items():
        if "/" in name:
            require((root / name).read_text().strip() == value, f"unexpected {name}")
    require(platform.release() == expected["kernel"], "unexpected kernel")
    require(command("clang", "--version").splitlines()[0] == LLVM, "unexpected clang")
    for entry in Path("/proc/cpuinfo").read_text().strip().split("\n\n"):
        fields = {
            k.strip(): v.strip()
            for line in entry.splitlines()
            if ":" in line
            for k, v in [line.split(":", 1)]
        }
        if fields.get("processor") == str(cpu):
            hardware = {
                k: fields[k] for k in ("model name", "stepping", "microcode", "flags")
            }
            require(
                paired.checksum(hardware) == paired.HARDWARE, "unexpected processor"
            )
            return hardware
    raise ValueError(f"missing processor {cpu}")


def check_host(m):
    """An implausible raw CPU tick count is a host exclusion on its own."""
    elapsed = m["activity"]["elapsed_ns"]
    for name, (ticks, _) in m["cpu_ticks_total_busy"].items():
        if not paired.plausible_ticks(ticks, elapsed):
            raise ValueError(f"CPU tick discrepancy {name} {ticks} {elapsed}")
    counters(m)
    budget(
        m,
        sum(
            batch["elapsed_ns"]
            for trace in m["traces"].values()
            for batch in trace["batches"]
        ),
    )


def exclusions(count, excluded):
    require(isinstance(excluded, list), "trial exclusion list")
    turns = Counter()
    last = 0
    for r in excluded:
        require(
            isinstance(r, dict)
            and r.keys() == {"part", "try", "reason"}
            and type(r["part"]) is type(r["try"]) is int
            and last <= r["part"] < count
            and r["try"] == turns[r["part"]] < TRIES - 1
            and reason(r["reason"]),
            "trial exclusion reason or order",
        )
        last = r["part"]
        turns[last] += 1
