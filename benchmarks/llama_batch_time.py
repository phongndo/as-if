"""Time whole models: one order of additions against llama.cpp, a minimal repair and ik_llama.cpp.

See llama-batch-plan.md. The programs come from benchmarks/llama_batch/build.sh. A group is one
model with one number of threads, and gives one archive. --check runs one block without a session.
"""

import argparse
import csv
import gzip
import hashlib
import json
import os
import random
import shutil
import signal
import statistics
import subprocess
from contextlib import ExitStack
from pathlib import Path

from pairs import bootstrap
from trial import Session, digest

BUILD = Path("build/llama-batch")
MODELS = Path(".local/refs")  # files or links with the names in FILES
NEW = "one-order"
# Program, environment, and whether the words may not depend on the batch or the threads
ARMS = {
    NEW: ("one-order", {"GGML_CPU_ONE_ORDER": "1"}, True),
    "stock": ("stock", {}, False),
    "minimal": ("minimal", {"GGML_CPU_TILED_MM": "0"}, True),
    "ik": ("ik", {}, False),
    "single": ("stock", {"UBATCH": "1"}, False),
}
FILES = {
    "8b": ("Qwen3-8B-Q4_K_M.gguf", "d98cdcbd03e17ce47681435b5150e34c1417f50b5c0019dd560e4882c5745785"),
    "1.5b": ("qwen2.5-1.5b-instruct-q4_k_m.gguf", "6a1a2eb6d15622bf3c96857206351ba97e1af16c30d7a74ee38970e434e9407e"),
    "q8_0": ("smol-q8_0.gguf", "36b71033d6849a44e793bb81086fa7316d3e798c71b04456f16a8df8a231b565"),
    "q4_0": ("smol-q4_0.gguf", "11b5545342d2683712f718b9a9af398ed63469e7ee2b82a669bc691e87458a92"),
    "bf16": ("smol-bf16.gguf", "bef8c9b880a1e40adba98323a4faba8da69b7798df0af3c94a4ccddb528795ca"),
    "f16": ("smol-f16.gguf", "563032eae383d5489cb5547f8d86ca297533cc82d02af2795bc13ad3217c561c"),
}  # fmt: skip
CELLS = {
    "p40": "prompt 40",
    "p512": "prompt 512",
    "decode": "decode 512 32",
    "p2048": "prompt 2048",
}
ALL, SHORT = tuple(CELLS), ("p40", "p512", "decode")
# Baseline, requests, rounds with fresh processes, blocks per round
GROUPS = {
    "8b-8": (("stock", ALL, 2, 5), ("ik", ALL, 2, 4)),
    "1.5b-8": (
        ("stock", ALL, 4, 5),
        ("minimal", ALL, 2, 5),
        ("ik", ALL, 2, 5),
        ("single", ("p512",), 1, 4),
    ),
    "1.5b-1": (("stock", SHORT, 2, 5),),
    **{f"{m}-8": (("stock", ALL, 4, 5),) for m in ("q8_0", "q4_0", "bf16", "f16")},
    "8b-16": (("stock", ALL, 2, 5), ("ik", ("p512", "decode"), 2, 3)),
    "1.5b-16": (("stock", ALL, 4, 5), ("minimal", ALL, 1, 5), ("ik", ALL, 1, 5)),
    **{f"{m}-16": (("stock", ALL, 4, 5),) for m in ("q8_0", "bf16")},
}
# A session has three parts of at most 13 minutes, so that one fits into a short quiet window. Each part
# holds whole groups. The groups with 16 threads leave no free core for the rest of the host. They are
# secondary, and a session is complete without them.
PARTS = {
    "1": ("8b-8",),
    "2": ("1.5b-8", "1.5b-1", "q8_0-8", "q4_0-8", "bf16-8", "f16-8"),
    "3": ("8b-16", "1.5b-16", "q8_0-16", "bf16-16"),
}
# CPUs of the workers and of this script. Eight workers fill one group of cores with a common cache, and
# the script sits in the other. With 16 workers the script sleeps on a sibling. It wakes after each
# request, and its load counts against the limits.
PLACES = {1: ([3], 12), 8: (list(range(8)), 12), 16: (list(range(16)), 31)}
WAIT = 0.01  # largest part of a timed command that a worker may wait for a CPU


class Host(Session):
    """The limits of trial.py for workers on one, eight or sixteen cores."""

    def __init__(self, out, threads, programs, exploratory):
        cpus, controller = PLACES[threads]
        super().__init__(out, cpus[0], programs, exploratory, controller_cpu=controller)
        self.team_cpus, self.team_siblings = cpus, []
        for n in cpus:
            path = Path(f"/sys/devices/system/cpu/cpu{n}/topology/thread_siblings_list")
            (sibling,) = {int(s) for s in path.read_text().split(",")} - {n}
            self.team_siblings.append(sibling)
        self.metadata.update(team_cpus=cpus, team_siblings=self.team_siblings)
        self.save()


class Server:
    """One loaded model. It is stopped while the other arm runs."""

    def __init__(self, program, model, threads, env, session):
        self.session = session
        cpus = ",".join(map(str, PLACES[threads][0]))
        self.p = subprocess.Popen(
            ["taskset", "-c", cpus, program, "serve", model, str(threads)],
            env=os.environ | env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1,
        )  # fmt: skip
        if self.p.stdin is None or self.p.stdout is None:
            raise ValueError("no pipes")
        self.stdin, self.stdout = self.p.stdin, self.p.stdout
        if self.line() != "ready":
            raise ValueError(f"{program} did not start")
        self.p.send_signal(signal.SIGSTOP)

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.p.kill()
        self.p.wait()

    def line(self):
        return self.stdout.readline().strip()

    def ask(self, request):
        """Nanoseconds, the longest wait of a thread, and a hash of the logits."""
        self.p.send_signal(signal.SIGCONT)
        self.stdin.write(request + "\n")
        answer = self.line().split()
        self.p.send_signal(signal.SIGSTOP)
        if len(answer) != 3:
            raise ValueError(f"no answer to {request}")
        if self.session:
            self.session.monitor()
        return int(answer[0]), int(answer[1]), answer[2]


def orders(key, turn, cells):
    """Cells of one block and which arm is first. Decode uses the cells that p512 has just filled."""
    rng = random.Random(f"{key}:{turn}")
    units = [
        ("p512", "decode") if c == "p512" and "decode" in cells else (c,)
        for c in cells
        if c != "decode"
    ]
    rng.shuffle(units)
    return [(unit, rng.random() < 0.5) for unit in units]


def compare(session, group, plan, copies, words, check):
    """All blocks of one baseline. Every arm must repeat its words, the clean arms in all groups."""
    base, cells, rounds, blocks = plan
    model, threads = group.rsplit("-", 1)
    path = MODELS / FILES[model][0]
    rows = {c: [] for c in cells}
    waits = dict.fromkeys((base, NEW), 0)
    spent = dict.fromkeys((base, NEW), 0)
    for turn in range(1 if check else rounds):
        with ExitStack() as stack:
            servers = {}
            for arm in (base, NEW):
                program, env, _ = ARMS[arm]
                fresh = copies / f"{base}-{turn}-{arm}"
                shutil.copy(BUILD / program / "model", fresh)
                servers[arm] = stack.enter_context(
                    Server(fresh, path, int(threads), env, session)
                )
            for server in servers.values():
                server.ask("prompt 512")
            for block in range(1 if check else blocks):
                for unit, new_first in orders(
                    f"{group}-{base}", f"{turn}.{block}", cells
                ):
                    found = {c: {} for c in unit}
                    for arm in (NEW, base) if new_first else (base, NEW):
                        for c in unit:
                            ns, wait, h = servers[arm].ask(CELLS[c])
                            if words.setdefault(f"{arm} {c}", h) != h:
                                raise ValueError(
                                    f"{group} {arm} {c}: other words than before"
                                )
                            waits[arm] += wait
                            spent[arm] += ns
                            if session and ns >= 500_000_000 and wait > WAIT * ns:
                                session.reject(
                                    f"{arm} {c}: a worker waited {wait} of {ns} ns"
                                )
                            found[c][arm] = ns, wait
                    for c in unit:
                        rows[c].append({
                            "block": f"{turn}.{block}", "first": NEW if new_first else base,
                            "baseline_ns": found[c][base][0], "candidate_ns": found[c][NEW][0],
                            "baseline_wait": found[c][base][1], "candidate_wait": found[c][NEW][1],
                        })  # fmt: skip
    for c, data in rows.items():
        medians = [
            statistics.median(r[f"{side}_ns"] for r in data)
            for side in ("baseline", "candidate")
        ]
        name = f"{group}-{c}-{base}-vs-{NEW}"
        if not session:
            print(
                f"{name}: {medians[0] / medians[1]:.2f} from one block, not a measurement"
            )
            continue
        for arm in waits:
            if waits[arm] > WAIT * spent[arm]:
                session.reject(
                    f"{group} {arm}: workers waited {waits[arm]} of {spent[arm]} ns"
                )
        with gzip.open(
            session.out / f"{name}.csv.gz", "wt", newline="", encoding="utf-8"
        ) as f:
            w = csv.DictWriter(f, fieldnames=data[0].keys())
            w.writeheader()
            w.writerows(data)
        stats = bootstrap([r["baseline_ns"] / r["candidate_ns"] for r in data])
        stats.update(baseline_ns=medians[0], candidate_ns=medians[1])
        session.metadata["runs"][name] = stats
        session.metadata["words"] = words
        session.save()
        low, high = stats["bootstrap_95"]
        print(f"{name:34} {medians[0] / 1e6:10.1f} {medians[1] / 1e6:10.1f} ms  "
              f"{stats['median_speedup']:.3f} [{low:.3f}, {high:.3f}]", flush=True)  # fmt: skip


def sha256(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def pure(words):
    """The words of the arms that must give one set for a model, with any number of threads."""
    return {k: h for k, h in words.items() if ARMS[k.split()[0]][2]}


def earlier(path):
    """The words of a complete group. An attempt that was rejected or cut off gets another name."""
    if not path.exists():
        return None
    manifest = path / "manifest.json"
    if manifest.exists():
        m = json.loads(manifest.read_text())
        if m["status"] == "complete":
            return m["words"]
    n = 1
    while (to := path.with_name(f"{path.name}.rejected{n}")).exists():
        n += 1
    path.rename(to)
    return None


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("groups", nargs="*", metavar="GROUP", help=" ".join(GROUPS))
    p.add_argument("--part", choices=PARTS, help="the groups of one part of a session")
    p.add_argument("--check", action="store_true")
    p.add_argument("--out", type=Path, help="one new directory per group is made here")
    p.add_argument("--exploratory", action="store_true", help="also in a changed tree")
    p.add_argument("--only", nargs="*", help="baselines, with --check or --exploratory")
    a = p.parse_args()
    if a.check == bool(a.out):
        p.error("use --check or --out")
    if a.part and a.groups:
        p.error("use --part or name the groups")
    if a.only and not (a.check or a.exploratory):
        p.error("a session runs every comparison")
    programs = [BUILD / name / "model" for name in ("stock", NEW, "minimal", "ik")]
    known, clean, rejected = {}, {}, []
    for group in a.groups or PARTS.get(a.part, GROUPS):
        model, threads = group.rsplit("-", 1)
        name, want = FILES[model]
        if model not in known:
            known[model] = sha256(MODELS / name)
        if known[model] != want:
            raise ValueError(f"{name}: {known[model]}")
        if a.out and (done := earlier(a.out / group)):
            print(f"{group} is complete")
            clean.setdefault(model, {}).update(pure(done))
            continue
        session = (
            None
            if a.check
            else Host(a.out / group, int(threads), programs, a.exploratory)
        )
        if session:
            session.metadata.update(
                group=group,
                model_sha256=want,
                plan=digest(repr(GROUPS[group]).encode()),
            )
        words = dict(clean.get(model, {}))
        copies = BUILD / "fresh"
        shutil.rmtree(copies, ignore_errors=True)
        copies.mkdir()
        try:
            for plan in GROUPS[group]:
                if not a.only or plan[0] in a.only:
                    compare(session, group, plan, copies, words, a.check)
            if session:
                session.finish()
        except (RuntimeError, ValueError) as error:
            if not session:
                raise
            if session.metadata["status"] != "excluded":
                session.metadata.update(status="excluded", reason=str(error))
                session.save()
            earlier(session.out)
            print(f"{group} rejected: {error}", flush=True)
            rejected.append(group)
            continue
        finally:
            shutil.rmtree(copies, ignore_errors=True)
        clean[model] = pure(words)
    if rejected:
        raise SystemExit("run the same command again for " + " ".join(rejected))


if __name__ == "__main__":
    main()
