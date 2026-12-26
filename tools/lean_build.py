#!/usr/bin/env python3
"""Run `lake build` with a RAM-aware LEAN_NUM_THREADS cap.

Prevents heavy kernel-reduction modules from OOM-killing builds on 16-32 GiB
hosts while keeping up to 4 threads on larger-memory machines. Set
LEAN_BUILD_THREADS (or pass --threads) to override the automatic budget.
"""

from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import sys
from pathlib import Path

if __package__:
    from tools import beam
else:
    import beam


def host_memory_gib() -> tuple[float | None, float | None]:
    """Return (total_gib, available_gib) from /proc/meminfo or macOS sysctl."""
    meminfo = Path("/proc/meminfo")
    if meminfo.is_file():
        total_kb = avail_kb = None
        for line in meminfo.read_text(encoding="utf-8").splitlines():
            if line.startswith("MemTotal:"):
                total_kb = int(line.split()[1])
            elif line.startswith("MemAvailable:"):
                avail_kb = int(line.split()[1])
        return (
            None if total_kb is None else total_kb / (1024.0 * 1024.0),
            None if avail_kb is None else avail_kb / (1024.0 * 1024.0),
        )
    if sys.platform == "darwin":
        try:
            raw = subprocess.check_output(
                ["sysctl", "-n", "hw.memsize"], text=True
            ).strip()
            total = int(raw) / (1024.0**3)
            return total, total
        except (OSError, ValueError, subprocess.CalledProcessError):
            return None, None
    return None, None


def hosted_limit(available: float | None, cores: int) -> int:
    """Reserve a GiB for the runner. A large proof can need four GiB."""
    if available is None or available < 8 or cores < 1:
        raise ValueError("insufficient or unknown Lean runner resources")
    return min(cores, int((available - 1) // 4))


def at_launch(threads: int, available: float | None) -> int:
    """Hosted overrides are ceilings. Honor explicit local settings."""
    if os.environ.get("GITHUB_ACTIONS") != "true":
        return threads
    return min(threads, hosted_limit(available, len(os.sched_getaffinity(0))))


def choose_threads(
    total_gib: float | None,
    available_gib: float | None,
    cpu_count: int | None,
    *,
    requested: int | None = None,
    override: int | None = None,
) -> int:
    """Select a safe LEAN_NUM_THREADS value for `lake build`."""
    if override is not None:
        if override < 1:
            raise ValueError("LEAN_BUILD_THREADS must be >= 1")
        return override

    limit = 4
    if total_gib is not None and total_gib <= 36.0:
        limit = 2
    if available_gib is not None:
        if available_gib < 10.0:
            limit = 1
        elif total_gib is not None and total_gib <= 36.0:
            limit = min(limit, max(1, int(available_gib // 7.0)))
        else:
            limit = min(limit, max(1, int(available_gib // 10.0)))
    if cpu_count is not None and cpu_count >= 1:
        limit = min(limit, cpu_count)
    if requested is not None and requested >= 1:
        limit = min(limit, requested)
    return max(1, limit)


def env_int(name: str) -> int | None:
    raw = os.environ.get(name, "").strip()
    if not raw:
        return None
    value = int(raw)
    if value < 1:
        raise ValueError(f"{name} must be >= 1")
    return value


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--threads",
        type=int,
        default=None,
        help="explicit LEAN_NUM_THREADS override (same as LEAN_BUILD_THREADS)",
    )
    parser.add_argument(
        "--print-threads",
        action="store_true",
        help="print the chosen LEAN_NUM_THREADS and exit without building",
    )
    parser.add_argument("targets", nargs="*", help="optional lake build targets")
    args = parser.parse_args(sys.argv[1:] if argv is None else argv)

    total_gib, avail_gib = host_memory_gib()
    override = (
        args.threads if args.threads is not None else env_int("LEAN_BUILD_THREADS")
    )
    threads = choose_threads(
        total_gib,
        avail_gib,
        os.cpu_count(),
        requested=env_int("LEAN_NUM_THREADS"),
        override=override,
    )
    threads = at_launch(threads, avail_gib)
    if args.print_threads:
        print(threads)
        return 0

    mem_note = ""
    if avail_gib is not None and total_gib is not None:
        mem_note = f" ({avail_gib:.1f}/{total_gib:.1f} GiB available)"
    elif total_gib is not None:
        mem_note = f" ({total_gib:.1f} GiB total)"
    if os.environ.get("GITHUB_ACTIONS") == "true":
        # The real project has just fetched its Mathlib dependencies.
        mem_note += f", {shutil.disk_usage('.').free / 2**30:.1f} GiB disk free"
    print(f"lean-build: LEAN_NUM_THREADS={threads}{mem_note}", flush=True)

    env = dict(os.environ, LEAN_NUM_THREADS=str(threads))
    # Lake would take a module that lean-beam saved for its own output.
    with beam.building() as dropped:
        if dropped:
            print(f"lean-build: dropped what lean-beam saved ({dropped})", flush=True)
        return subprocess.run(
            ["lake", "build", *args.targets], check=False, env=env
        ).returncode


if __name__ == "__main__":
    raise SystemExit(main())
