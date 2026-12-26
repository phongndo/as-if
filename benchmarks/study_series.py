"""One acquisition and replay policy for complete single-thread studies on z.

A study specifies its inputs, schedule and dispatch checks. This layer owns
CPU admission, build identity, exclusions, chronology and file freshness.
A part is the smallest retriable unit. A series cannot resume after failure.
"""

import json
import re
import sys
import time

import activity_check as host
import paired_evidence as paired
import parts
import record
from record import require
from trial import command, utc_second

SOURCES = (
    "benchmarks/activity_check.py",
    "benchmarks/paired-protocol.md",
    "benchmarks/study_series.py",
    "benchmarks/paired_batches.py",
    "benchmarks/batch_stats.py",
    "benchmarks/fresh.py",
    "benchmarks/parts.py",
    "benchmarks/record.py",
    "benchmarks/resample.py",
    "benchmarks/trial.py",
    "benchmarks/pairs.py",
    "benchmarks/paired_evidence.py",
)


def run(plan, cpu):
    directory = plan.output(cpu)
    directory.mkdir(parents=True, exist_ok=False)
    if not parts.run(
        directory,
        len(plan.schedule(cpu)),
        host.TRIES,
        12 * 3600,
        [sys.executable, "-BO", plan.DRIVER, "--cpu", str(cpu)],
        host=host.HOST_FAILURES,
    ):
        raise SystemExit(f"incomplete {plan.DRIVER} series")


def start(args, hardware, **fields):
    session = host.CheckedSession(args.out, args.cpu, [], False)
    thread = time.thread_time_ns()
    m = session.metadata
    require(m["hardware"] == hardware, "CPU identity mismatch")
    for key, value in host.machine_fields(args.cpu).items():
        require(m.get(key) == value, f"unexpected {key}")
    # Use the same interval as Session.finish and the activity windows.
    start = time.time_ns() - (time.monotonic_ns() - session.start_sched[0])
    m.update(
        utc_start_ns=start,
        utc_start=utc_second(start),
        window_cpu_ticks=[],
        inputs={},
        **fields,
    )
    return session, thread


def finish(session, thread, *, record_end_ns=False):
    session.metadata["thread_cpu_ns"] = time.thread_time_ns() - thread
    session.finish(verify=host.check_host, record_end_ns=record_end_ns)


def environment(plan, m, cpu, part, identity, keys, **fields):
    expected = {
        "command": [
            plan.DRIVER,
            "--cpu",
            str(cpu),
            "--part",
            str(part),
            "--out",
            str(plan.output(cpu) / str(part)),
        ],
        "revision": identity["revision"],
        "status": "complete",
        "changes": "",
        "exploratory": False,
        **host.machine_fields(cpu),
        "fixture": plan.FIXTURE_SHA,
        **fields,
    }
    variable = {
        "hardware",
        "libraries",
        "artifacts",
        "utc_start",
        "utc_start_ns",
        "utc_end",
        "thread_cpu_ns",
        "windows",
        "window_cpu_ticks",
        "activity",
        "cpu_ticks_total_busy",
        "copies",
        "inputs",
        "traces",
        "runs",
    }
    require(m.keys() == expected.keys() | variable, "study manifest fields")
    for k, v in expected.items():
        require(paired.checksum(m[k]) == paired.checksum(v), f"unexpected {k}")
    require(paired.checksum(m["hardware"]) == paired.HARDWARE, "study CPU identity")
    require(paired.checksum(m["artifacts"]) == identity["artifacts"], "study build")
    plan.verify_libraries(m["libraries"])
    copies = m["copies"]
    require(
        isinstance(copies, dict)
        and copies.keys() == keys
        and all(map(record.sha256_ok, copies.values()))
        and len(set(copies.values())) == len(keys),
        "fresh library identities",
    )
    host.counters(m)


def series(plan, replay, path, cpu, identity, previous, seen):
    schedule = plan.schedule(cpu)
    i = 0

    def read(files):
        nonlocal i
        require(i < len(schedule), "unexpected part")
        result = replay(files, cpu, i, identity)
        i += 1
        return result

    accepted, excluded = parts.load_parts(path, read, host=host.HOST_FAILURES)
    require(len(accepted) == len(schedule), "incomplete series")
    host.exclusions(len(accepted), excluded)
    rows = []
    for group, start, stop, copies in accepted:
        require(previous <= start, "overlapping parts")
        require(seen.isdisjoint(copies), "file copy repeated between parts")
        rows.extend(group)
        seen.update(copies)
        previous = stop
    return rows, excluded, previous


def save(plan, artifacts, series, analyze, archive, dest):
    """Validate both studies on the clean revision before writing either."""
    require(
        not command("jj", "diff", "--summary"), "acquire on the clean study revision"
    )
    identity = {
        "revision": command("jj", "log", "-r", "@-", "--no-graph", "-T", "commit_id"),
        "artifacts": paired.checksum(artifacts()),
    }
    outputs, cells, seen, previous = {}, [], set(), 0
    for cpu in host.CPUS:
        local = plan.output(cpu).with_suffix(".tar.gz")
        parts.save(plan.output(cpu), len(plan.schedule(cpu)), local)
        results, _, previous = series(local, cpu, identity, previous, seen)
        cells.extend(results)
        outputs[archive(cpu)] = local.read_bytes()
    analyze(cells)
    outputs[dest] = (json.dumps(identity, indent=2) + "\n").encode()
    require(not any(p.exists() for p in outputs), "study archive already exists")
    for path, data in outputs.items():
        with path.open("xb") as f:
            f.write(data)


def read_identity(path):
    identity = json.loads(path.read_bytes(), object_pairs_hook=record.unique_fields)
    require(
        identity.keys() == {"revision", "artifacts"}
        and re.fullmatch("[0-9a-f]{40}", identity["revision"])
        and record.sha256_ok(identity["artifacts"]),
        "study identity",
    )
    return identity
