#!/usr/bin/env python3
"""Two-tier flock host scheduler shared across workspaces of one repository.

Modes:
- build (default): takes one of N shared build/test slots (default 2) once
  enough memory is available.
- heavy: takes the single heavy-build/replay slot plus one build slot, so at
  most one heavy Lean/solver job runs at once.
- quiet: exclusive benchmark lease. Blocks new arrivals at the admission gate,
  drains heavy and all build slots, checks free memory and 1-minute load
  average, then runs the command alone.

All locks use kernel flock, so an OOM kill or crash releases them immediately.
"""

from __future__ import annotations

import argparse
import errno
import fcntl
import json
import os
import signal
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

EX_TEMPFAIL = 75
ROOT = Path(__file__).resolve().parents[1]


def default_lock_dir() -> Path:
    if env := os.environ.get("AS_IF_LOCK_DIR"):
        return Path(env)
    try:
        root = subprocess.check_output(
            ["jj", "workspace", "root", "--name", "default"],
            cwd=ROOT,
            stderr=subprocess.DEVNULL,
            text=True,
        ).strip()
        if root:
            return Path(root) / ".local" / "locks" / "zlock"
    except (OSError, subprocess.CalledProcessError):
        pass
    return ROOT / ".local" / "locks" / "zlock"


def available_gib() -> float | None:
    """Return available host memory in GiB on Linux, or None when unknown."""
    meminfo = Path("/proc/meminfo")
    if meminfo.is_file():
        for line in meminfo.read_text(encoding="utf-8").splitlines():
            if line.startswith("MemAvailable:"):
                parts = line.split()
                if len(parts) >= 2:
                    return int(parts[1]) / (1024.0 * 1024.0)
    return None


def load_1m() -> float | None:
    try:
        return os.getloadavg()[0]
    except OSError:
        return None


def _open_lock(path: Path) -> int:
    path.parent.mkdir(parents=True, exist_ok=True)
    return os.open(path, os.O_CREAT | os.O_RDWR, 0o644)


def _try_flock(fd: int) -> bool:
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return True
    except BlockingIOError:
        return False
    except OSError as exc:
        if exc.errno in (errno.EAGAIN, errno.EACCES):
            return False
        raise


def _write_meta(fd: int, payload: dict[str, Any]) -> None:
    data = (json.dumps(payload, sort_keys=True) + "\n").encode("utf-8")
    os.lseek(fd, 0, os.SEEK_SET)
    os.ftruncate(fd, 0)
    os.write(fd, data)


def _clear_and_close(fds: list[int], clear_first: bool = True) -> None:
    for i, fd in enumerate(fds):
        try:
            if clear_first and i == 0:
                os.lseek(fd, 0, os.SEEK_SET)
                os.ftruncate(fd, 0)
        except OSError:
            pass
        try:
            os.close(fd)
        except OSError:
            pass


def _read_text(path: Path) -> str:
    try:
        return path.read_text(encoding="utf-8").strip()
    except OSError:
        return ""


def probe_status(lock_dir: Path, slots: int = 2) -> dict[str, Any]:
    """Report which lock files are actively held without blocking."""
    names = ["gate", "heavy", *(f"slot-{i}" for i in range(slots))]
    held: dict[str, Any] = {}
    for name in names:
        path = lock_dir / f"{name}.lock"
        if not path.exists():
            continue
        fd = _open_lock(path)
        try:
            if _try_flock(fd):
                fcntl.flock(fd, fcntl.LOCK_UN)
            else:
                raw = _read_text(path)
                try:
                    held[name] = json.loads(raw) if raw else {"raw": ""}
                except json.JSONDecodeError:
                    held[name] = {"raw": raw}
        finally:
            os.close(fd)
    return {
        "lock_dir": str(lock_dir),
        "slots": slots,
        "available_gib": available_gib(),
        "load_1m": load_1m(),
        "held": held,
    }


def _deadline_exceeded(deadline: float | None) -> bool:
    return deadline is not None and time.monotonic() >= deadline


def _sleep_step(deadline: float | None, poll: float) -> None:
    if deadline is None:
        time.sleep(poll)
        return
    remaining = deadline - time.monotonic()
    if remaining > 0:
        time.sleep(min(poll, remaining))


def _acquire_blocking(fd: int, deadline: float | None, poll: float) -> bool:
    while True:
        if _try_flock(fd):
            return True
        if _deadline_exceeded(deadline):
            return False
        _sleep_step(deadline, poll)


def acquire(
    lock_dir: Path,
    mode: str,
    *,
    slots: int = 2,
    min_free_gib: float = 8.0,
    max_load: float = 0.7,
    wait: float | None = None,
    poll: float = 0.25,
    owner: dict[str, Any] | None = None,
) -> tuple[list[int], str]:
    """Acquire locks for mode and return (held_fds, reason_or_slot_name).

    Returns ([], reason) on timeout without holding any file descriptors.
    """
    if slots < 1:
        raise ValueError("slots must be >= 1")
    if mode not in ("build", "heavy", "quiet"):
        raise ValueError(f"unknown mode: {mode}")

    deadline = None if wait is None else time.monotonic() + max(0.0, wait)
    meta = dict(owner or {})
    meta.setdefault("pid", os.getpid())
    meta.setdefault("mode", mode)
    meta.setdefault("utc_start", time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()))

    gate_path = lock_dir / "gate.lock"
    heavy_path = lock_dir / "heavy.lock"
    slot_paths = [lock_dir / f"slot-{i}.lock" for i in range(slots)]

    if mode == "quiet":
        held: list[int] = []
        gate_fd = _open_lock(gate_path)
        if not _acquire_blocking(gate_fd, deadline, poll):
            os.close(gate_fd)
            return [], "gate busy (another quiet lease or arrival holds it)"
        held.append(gate_fd)
        _write_meta(gate_fd, {**meta, "state": "draining"})
        try:
            for path in (heavy_path, *slot_paths):
                fd = _open_lock(path)
                if not _acquire_blocking(fd, deadline, poll):
                    os.close(fd)
                    _clear_and_close(held)
                    return [], f"timed out draining {path.name}"
                held.append(fd)
            while True:
                avail = available_gib()
                if avail is not None and avail < min_free_gib:
                    if _deadline_exceeded(deadline):
                        _clear_and_close(held)
                        return (
                            [],
                            f"only {avail:.1f} GiB available (< {min_free_gib:g} GiB)",
                        )
                    _sleep_step(deadline, poll)
                    continue
                load = load_1m()
                if max_load > 0 and load is not None and load > max_load:
                    if _deadline_exceeded(deadline):
                        _clear_and_close(held)
                        return [], f"host load {load:.2f} > {max_load:g}"
                    _sleep_step(deadline, poll)
                    continue
                break
            _write_meta(gate_fd, {**meta, "state": "running"})
            return held, "quiet"
        except BaseException:
            _clear_and_close(held)
            raise

    # Shared build or single heavy mode. Never block while holding gate.lock so
    # an incoming quiet lease can always take gate.lock and drain active slots.
    last_reason = "no free slot"
    while True:
        avail = available_gib()
        if avail is not None and avail < min_free_gib:
            last_reason = f"only {avail:.1f} GiB available (< {min_free_gib:g} GiB)"
            if _deadline_exceeded(deadline):
                return [], last_reason
            _sleep_step(deadline, poll)
            continue

        gate_fd = _open_lock(gate_path)
        if not _try_flock(gate_fd):
            os.close(gate_fd)
            last_reason = "admission gate held (quiet lease active or draining)"
            if _deadline_exceeded(deadline):
                return [], last_reason
            _sleep_step(deadline, poll)
            continue

        held = []
        try:
            if mode == "heavy":
                hfd = _open_lock(heavy_path)
                if not _try_flock(hfd):
                    os.close(hfd)
                    last_reason = "heavy slot busy"
                    held = []
                else:
                    held.append(hfd)
            if mode == "build" or held:
                chosen: int | None = None
                chosen_name = ""
                for idx, path in enumerate(slot_paths):
                    sfd = _open_lock(path)
                    if _try_flock(sfd):
                        chosen = sfd
                        chosen_name = f"slot-{idx}"
                        break
                    os.close(sfd)
                if chosen is not None:
                    # Keep the primary metadata fd first for cleanup.
                    held.insert(0, chosen)
                    _write_meta(chosen, {**meta, "slot": chosen_name})
                    if mode == "heavy":
                        _write_meta(held[1], {**meta, "slot": chosen_name})
                    os.close(gate_fd)
                    return held, chosen_name
                _clear_and_close(held, clear_first=False)
                last_reason = f"all {slots} build slots busy"
        except BaseException:
            _clear_and_close(held, clear_first=False)
            os.close(gate_fd)
            raise
        os.close(gate_fd)
        if _deadline_exceeded(deadline):
            return [], last_reason
        _sleep_step(deadline, poll)


def run_locked(
    cmd: list[str],
    *,
    lock_dir: Path,
    mode: str,
    slots: int = 2,
    min_free_gib: float = 8.0,
    max_load: float = 0.7,
    wait: float | None = None,
    poll: float = 0.25,
    label: str = "",
) -> int:
    owner = {
        "pid": os.getpid(),
        "mode": mode,
        "workspace": label or Path.cwd().name,
        "command": " ".join(cmd)[:240],
        "utc_start": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }
    held, info = acquire(
        lock_dir,
        mode,
        slots=slots,
        min_free_gib=min_free_gib,
        max_load=max_load,
        wait=wait,
        poll=poll,
        owner=owner,
    )
    if not held:
        print(f"zlock: unavailable ({info})", file=sys.stderr)
        return EX_TEMPFAIL

    child: subprocess.Popen[bytes] | None = None

    def _forward(signum: int, _frame: Any) -> None:
        if child is not None and child.poll() is None:
            try:
                child.send_signal(signum)
            except OSError:
                pass

    prev_int = signal.signal(signal.SIGINT, _forward)
    prev_term = signal.signal(signal.SIGTERM, _forward)
    try:
        child = subprocess.Popen(cmd, close_fds=True)
        return child.wait()
    finally:
        signal.signal(signal.SIGINT, prev_int)
        signal.signal(signal.SIGTERM, prev_term)
        # Clear metadata on every fd we wrote to before closing.
        for fd in held:
            try:
                os.lseek(fd, 0, os.SEEK_SET)
                os.ftruncate(fd, 0)
            except OSError:
                pass
            try:
                os.close(fd)
            except OSError:
                pass


def parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--mode",
        choices=("build", "heavy", "quiet"),
        default="build",
        help="lock tier: build (shared), heavy (1 at a time), quiet (exclusive)",
    )
    parser.add_argument(
        "--slots",
        type=int,
        default=int(os.environ.get("ZLOCK_SLOTS", "2")),
        help="concurrent build slots (default 2)",
    )
    parser.add_argument(
        "--min-free-gib",
        type=float,
        default=float(os.environ.get("ZLOCK_MIN_FREE_GIB", "8")),
        help="minimum available host RAM in GiB before starting (default 8)",
    )
    parser.add_argument(
        "--max-load",
        type=float,
        default=float(os.environ.get("ZLOCK_MAX_LOAD", "0.7")),
        help="quiet-mode 1-minute load ceiling; <=0 disables check (default 0.7)",
    )
    default_wait = os.environ.get("ZLOCK_WAIT")
    parser.add_argument(
        "--wait",
        type=float,
        default=None if not default_wait else float(default_wait),
        help="seconds to wait before exiting 75; omit to wait until available",
    )
    parser.add_argument(
        "--poll",
        type=float,
        default=0.5,
        help="polling interval in seconds while waiting (default 0.5)",
    )
    parser.add_argument(
        "--lock-dir",
        type=Path,
        default=None,
        help="override lock directory (default: default workspace .local/locks/zlock)",
    )
    parser.add_argument("--label", default="", help="owner label recorded in lock file")
    parser.add_argument(
        "--status",
        action="store_true",
        help="print live lock holders, free RAM and load as JSON and exit",
    )
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args(argv)
    if args.command and args.command[0] == "--":
        args.command = args.command[1:]
    if not args.status and not args.command:
        parser.error("provide a command to run, or --status")
    return args


def main(argv: list[str] | None = None) -> int:
    args = parse_args(sys.argv[1:] if argv is None else argv)
    lock_dir = args.lock_dir or default_lock_dir()
    if args.status:
        print(json.dumps(probe_status(lock_dir, slots=args.slots), indent=2))
        return 0
    return run_locked(
        args.command,
        lock_dir=lock_dir,
        mode=args.mode,
        slots=args.slots,
        min_free_gib=args.min_free_gib,
        max_load=args.max_load,
        wait=args.wait,
        poll=args.poll,
        label=args.label,
    )


if __name__ == "__main__":
    raise SystemExit(main())
