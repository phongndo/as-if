"""Wire protocol and independent observations for the pinned ggml pool."""

import os
import struct
import subprocess
from contextlib import contextmanager
from dataclasses import dataclass

from greedy import STRIDE, VOCAB, check_state, require, state_size, words
from inference_wait import InferenceWait, verify_samples
from llama import BIN, MODEL

IMAGES = ("team", "team-alt")


def cpus(primary, count):
    require(1 <= count <= 8 and primary >= count - 1, "invalid pool")
    return [primary, *range(primary - count + 1, primary)]


class Team:
    """One pool per child. Verify identity and placement on every command.

    When timing, keep each worker's wait counter and apply the exclusion
    separately. A smooth average could hide a problem on just one core.
    """

    def __init__(self, primary, count, reject=None):
        self.count = count
        self.cpus = cpus(primary, count)
        self.tids = None
        self.watches = (
            [
                InferenceWait(cpu, lambda why, c=cpu: reject(f"CPU {c}: {why}"))
                for cpu in self.cpus
            ]
            if reject
            else []
        )
        self.samples = []

    def observe(self, read, pid, elapsed, main_wait=None):
        entries = list(struct.iter_unpack("<4Q", read(32 * self.count)))
        tids, cores, run, wait = (list(col) for col in zip(*entries))
        require(
            elapsed > 0
            and tids[0] == pid
            and min(tids) > 0
            and len(set(tids)) == self.count
            and cores == self.cpus,
            "pool clocks or topology",
        )
        require(main_wait is None or main_wait == wait[0], "wrong primary wait")
        if self.tids is None:
            self.tids = tids
        require(tids == self.tids, "changed workers")
        for tid, core in zip(tids, cores, strict=True):
            require(os.sched_getaffinity(tid) == {core}, "worker unpinned")
        for i, watch in enumerate(self.watches):
            watch.sample(elapsed, wait[i])
        self.samples.append([elapsed, run, wait])

    def finish(self):
        for watch in self.watches:
            watch.finish()
        return {"cpus": self.cpus, "tids": self.tids, "samples": self.samples}


def verify_team(stats, rows, arms, cores):
    """Replay every runnable-wait exclusion with the order in the CSV."""
    pool = stats["pool"]
    size = len(cores)
    require(
        pool["cpus"] == cores
        and len(pool["tids"]) == size == len(set(pool["tids"]))
        and all(type(n) is int and n > 0 for n in pool["tids"]),
        "worker identities",
    )
    samples = pool["samples"]
    for _, run, wait in samples:
        require(
            len(run) == len(wait) == size
            and all(type(t) is int and t >= 0 for t in [*run, *wait]),
            "worker counters",
        )
    for i in range(size):
        require(sum(run[i] for _, run, _ in samples) > 0, "no worker activity")
        worker = [[elapsed, wait[i]] for elapsed, _, wait in samples]
        verify_samples(dict(stats, inference_ns=worker), rows, arms)
        if i == 0:
            require(
                worker == stats["inference_ns"], "inconsistent primary measurements"
            )


@dataclass(frozen=True)
class Request:
    raw: bytes
    prefix: int
    all_rows: bool

    @property
    def count(self):
        return len(self.raw) // 4

    @property
    def steps(self):
        return self.count - self.prefix

    @property
    def rows(self):
        return (self.prefix if self.all_rows else 1) + self.steps

    def source(self):
        require(
            1 <= self.prefix <= 128
            and 0 <= self.steps <= 128
            and len(self.raw) == 4 * self.count
            and max(memoryview(self.raw).cast("I")) < VOCAB,
            "bad teacher input",
        )
        return words([int(self.all_rows), self.prefix, self.steps]) + self.raw


@contextmanager
def teacher(image, team):
    cpu = team.cpus[0]
    args = [
        "taskset",
        "-c",
        str(cpu),
        BIN / image,
        MODEL,
        str(cpu),
        str(team.count),
        "--teacher",
    ]
    with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        stdin, stdout = proc.stdin, proc.stdout
        assert stdin is not None and stdout is not None

        def read(n):
            data = stdout.read(n)
            require(len(data) == n, f"{image}: truncated reply, status {proc.poll()}")
            return data

        def run(policy, request):
            cmd = words([ord(policy)]) + request.source()
            stdin.write(cmd)
            stdin.flush()
            require(read(len(cmd)) == cmd, "different teacher command or input")
            (elapsed,) = struct.unpack("<Q", read(8))
            team.observe(read, proc.pid, elapsed)
            n = STRIDE * request.rows
            data = read(n + state_size(request.count))
            check_state(memoryview(data)[n:], request.count)
            return elapsed, data

        try:
            yield run
            stdin.close()
            require(
                not stdout.read(1) and proc.wait() == 0,
                f"{image} trailing data or failure",
            )
        finally:
            if proc.poll() is None:
                proc.kill()
