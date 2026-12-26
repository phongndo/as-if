"""Synthetic ten-second single-thread session for portable replay tests."""

from copy import deepcopy
from typing import Any

import activity_check
import paired_evidence as paired
import trial


def session(where, part, plan, library, copies, controls, **extra):
    s = trial.Session.__new__(trial.Session)
    s.exploratory = False
    s.out = where
    s.check_pin = s.save = s.monitor = lambda: None
    cpu = 11
    load = {
        "ticks": 1000,
        "elapsed_ns": 10**10,
        "wait_ns": 0,
        "foreign": 0.0,
        "peak": 0.0,
        "sibling": 0.0,
    }
    identity = {
        "revision": "a" * 40,
        "artifacts": paired.checksum({"example": "0" * 64}),
    }
    m: dict[str, Any] = {
        "command": [
            plan.DRIVER,
            "--cpu",
            "11",
            "--part",
            str(part),
            "--out",
            str(plan.output(cpu) / str(part)),
        ],
        "revision": identity["revision"],
        "clang": activity_check.LLVM,
        "exploratory": False,
        "changes": "",
        "cpu": cpu,
        "kernel": "6.18.67",
        "hardware": {},
        "schedstat": "thread-self",
        "status": "complete",
        "topology/thread_siblings_list": "11,27",
        "cache/index3/shared_cpu_list": "8-15,24-31",
        "cpufreq/scaling_governor": "performance",
        "cpufreq/scaling_driver": "amd-pstate-epp",
        "observed_cpus": [f"cpu{i}" for i in range(32)],
        "cpu_ticks_total_busy": {
            f"cpu{i}": [1000, 1000 if i == cpu else 0] for i in range(32)
        },
        "windows": [load],
        "activity": load,
        "thread_cpu_ns": 9 * 10**9,
        "utc_start_ns": 1767225600 * 10**9,
        "utc_start": "2026-01-01T00:00:00Z",
        "utc_end": "2026-01-01T00:00:10Z",
        "artifacts": {"example": "0" * 64},
        "libraries": library,
        "fixture": plan.FIXTURE_SHA,
        "copies": copies,
        "controls": controls,
        **extra,
        "runs": {},
        "inputs": {},
        "traces": {},
    }
    m["window_cpu_ticks"] = [deepcopy(m["cpu_ticks_total_busy"])]
    s.metadata = m
    return s, m, identity
