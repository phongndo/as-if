"""Compare complete online trajectories and diagnostic, uncommitted branches."""

import argparse
import hashlib
import json
import os
import subprocess
from contextlib import ExitStack
from pathlib import Path

from greedy import (
    IMAGES,
    PLAIN,
    SERIAL,
    STOCK,
    STRIDE,
    VOCAB,
    command,
    driver,
    require,
    schedule,
    source,
    words,
)
from greedy_inputs import ARMS, LIMIT, PROMPTS, SEEDS, SUITES, prompt
from llama import BIN, MODEL, WEIGHTS
from llama import driver as teacher
from matrix import witness
from trial import digest

REFERENCES = "bcb353b80d83830b884ed0137311e8dfe99190f798d88746930c0df73d063d92"


def corpus():
    return [(group, seed) for group in PROMPTS for seed in SEEDS]


def key(group, seed):
    return f"{group}-{seed}"


def checksum(value):
    return digest(json.dumps(value, sort_keys=True).encode())


def arms(group):
    return sorted(
        {arm for target, b, c in SUITES.values() if target == group for arm in (b, c)}
    )


def counts(trace):
    return (
        len(trace),
        sum(n - 1 for _, n in trace),
        sum(len(t) - 1 for t, _ in trace),
        sum(n < len(t) for t, n in trace),
    )


def reference(base, group, seed, show=False):
    p = prompt(group, seed)
    ref = base(p, SERIAL, LIMIT)
    if show:
        print(
            f"{key(group, seed)}: {len(ref.prefix)}+{len(ref.generated)}, "
            f"end={ref.stopped}, {digest(source(p, LIMIT))} {digest(ref.observation())}"
        )
        print(f"  {ref.text!r}")
        for name in arms(group):
            trace = schedule(ref.prefix, ref.generated, ARMS[name], LIMIT)
            print(f"  {name}: {counts(trace)}")
    return ref


class Totals:
    def __init__(self):
        self.requests = self.tokens = self.calls = self.observed = self.kv = 0
        self.staged = self.bytes = self.compares = self.restores = 0
        self.hashes = hashlib.sha256()

    def add(self, ref, got):
        self.requests += 1
        self.tokens += len(got.generated)
        self.calls += len(got.trace)
        self.observed += len(got.logit_bytes) // 4
        self.kv += len(got.kv)
        n, size, compares, restores = got.checks
        self.staged += n
        self.bytes += size
        self.compares += compares
        self.restores += restores
        require(ref.payload == got.payload, "different reference bytes")
        self.hashes.update(got.observation())
        for offered, kept in got.trace:
            self.hashes.update(words([len(offered), kept, *offered]))

    def report(self, name):
        print(
            f"{name}: {self.requests} requests, {self.tokens} generated IDs, {self.calls} calls, "
            f"{self.observed} returned score words, {self.kv} final KV bytes; "
            f"shadow {self.staged} rows ({self.staged * VOCAB} words), "
            f"{self.compares} KV comparisons ({self.bytes} bytes), {self.restores} restores; "
            f"{self.hashes.hexdigest()}",
            flush=True,
        )


def check_corpus(base, variants, diagnostic):
    refs = {}
    totals = {image: Totals() for image in variants}
    audit = Totals()
    for group, seed in corpus():
        p = prompt(group, seed)
        ref = reference(base, group, seed, show=not variants)
        refs[key(group, seed)] = ref.fingerprint()
        for name in arms(group):
            arm = ARMS[name]
            for image, run in variants.items():
                totals[image].add(ref, run(p, arm, LIMIT, reference=ref))
            if diagnostic and arm[0] != "S":
                got = diagnostic(p, arm, LIMIT, audit=True, reference=ref)
                audit.add(ref, got)
        print(f"checked {key(group, seed)}", flush=True)
    for image, total in totals.items():
        total.report(image)
    if diagnostic:
        audit.report("diagnostic")
    print(f"reference set: {checksum(refs)}", flush=True)
    require(checksum(refs) == REFERENCES, "different complete reference set")
    return refs


def control(base, run):
    # Use the original tokenizer input and two independently maintained drivers.
    with teacher("smol-stock", 41, 0, 29) as (raw, stock):
        prev = stock(0)[1]
    p = (2, tuple(memoryview(raw).cast("I")))
    ref = base(p, SERIAL, 8)
    batch = base(p, STOCK, 8)
    rows = run(p, ARMS["adjust"], 8, audit=True, reference=ref)
    require(prev == batch.logit_bytes[:STRIDE], "unexpected batched logits")
    witness(raw, prev, rows.logit_bytes[:STRIDE], ref.logit_bytes[:STRIDE], False)
    require(batch.generated[0] == 3711 and ref.generated[0] == 2049, "greedy witness")
    old, new = base(p, STOCK, 0), base(p, SERIAL, 0)
    require(
        old.prefix == new.prefix and old.kv != new.kv, "missing stored KV divergence"
    )
    require(
        old.logit_bytes == prev and new.logit_bytes == ref.logit_bytes[:STRIDE],
        "unstable prompt evaluation",
    )
    run(p, ARMS["adjust"], 0, audit=True, reference=new)
    print(
        f"same prompt, {sum(x != y for x, y in zip(old.kv, new.kv))} of {len(old.kv)} KV bytes "
        f"changed, stock {digest(old.kv)}, serial {digest(new.kv)}"
    )
    print(
        f"41-token witness: stock {batch.generated}, serial and verified {ref.generated}"
    )


def boundaries(base, run):
    totals = Totals()
    # The supplied suffixes below are exclusively rejection/stop fixtures.
    # At every possible cut, keep a true prefix and then force an error.
    p = (2, (351, 2340, 643, 9549, 256, 72, 361, 681))
    ref = base(p, SERIAL, 15)
    require(
        len(ref.generated) == 15 and not ref.stopped, "need 15 nonterminal decisions"
    )
    for cut in range(1, 13):
        guesses = list(ref.generated[1:12])
        if cut < 12:
            guesses[cut - 1] = (ref.generated[cut] + 1) % VOCAB
        got = run(p, ("U", "F", 12), 15, audit=True, guesses=guesses, reference=ref)
        require(got.trace[0][1] == cut, f"wrong cutoff {cut}")
        totals.add(ref, got)
    # EOG at the head, inside the proposal and exactly at the token cap.
    original = (1, "Answer only with the word yes. Is water wet?")
    ref = base(original, SERIAL, 96)
    require(ref.stopped, "expected a natural terminal response")
    for keep in sorted({1, min(2, len(ref.generated)), min(8, len(ref.generated))}):
        prefix = ref.prefix + ref.generated[:-keep]
        for room in (keep, keep + 3):
            p = (2, prefix)
            tail = base(p, SERIAL, room)
            require(
                tail.generated == ref.generated[-keep:] and tail.stopped,
                "terminal prefix",
            )
            guesses = (*tail.generated[1:], 341, 283, 302)
            got = run(
                p,
                ("U", "F", keep + 3),
                room,
                audit=True,
                guesses=guesses,
                reference=tail,
            )
            require(
                len(got.trace) == 1 and got.trace[0][1] == keep,
                "terminal committed wrong",
            )
            totals.add(tail, got)
    # Capacity endpoints, partial last tiles, and transitions near 64/128.
    for length, cap in [
        (1, 0),
        (2, 1),
        (3, 2),
        (62, 4),
        (63, 8),
        (64, 7),
        (65, 12),
        (117, 14),
        (127, 3),
        (128, 0),
        (128, 128),
    ]:
        p = (2, (tuple(range(400, 413)) * 10)[:length])
        ref = base(p, SERIAL, cap)
        if cap == 128:
            require(
                len(ref.generated) == 128, "test must exercise the final context cell"
            )
        got = run(p, ARMS["adjust"], cap, audit=True, reference=ref)
        totals.add(ref, got)
    totals.report("boundary")


def invalid(image, cpu):
    p = (2, (321,))
    requests = [
        command(p, ("U", "F", 2), 2, guesses=[333]),
        command(p, ("U", "A", 129), 1),
        command(p, ("U", "A", 2), 129),
        command((2, (VOCAB,)), SERIAL, 1),
        command(p, ("S", "B", 2), 2),
        command(p, SERIAL, 1)[:-1],
    ]
    for data in requests:
        rc = subprocess.run(
            ["taskset", "-c", str(cpu), BIN / image, MODEL, str(cpu)],
            check=False,
            input=data,
            capture_output=True,
            timeout=10,
        )
        require(
            rc.returncode == 2 and len(rc.stdout) == VOCAB,
            f"{image}: malformed request",
        )
    for arg, status in (("-1", 2), ("x", 2), (str(cpu ^ 1), 1)):
        rc = subprocess.run(
            ["taskset", "-c", str(cpu), BIN / image, "/dev/null", arg],
            check=False,
            input=b"",
            capture_output=True,
            timeout=10,
        )
        require(
            rc.returncode == status
            and not rc.stdout
            and (status != 1 or b"inference CPU pin" in rc.stderr),
            f"{image}: monitor",
        )
    print(f"{image}: {len(requests) + 3} invalid controls rejected", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpu", type=int, default=11)
    parser.add_argument("--controller", type=int, default=6)
    parser.add_argument(
        "--stage",
        choices=("reference", "boundaries", "check", "sanitize"),
        default="check",
    )
    parser.add_argument(
        "--save", type=Path, help="save the reproduced reference IDs and hashes"
    )
    args = parser.parse_args()
    if args.save and args.stage != "reference":
        parser.error("--save needs --stage reference")
    require(digest(MODEL.read_bytes()) == WEIGHTS, "model digest")
    os.sched_setaffinity(0, {args.controller})
    sanitize = args.stage == "sanitize"
    with ExitStack() as stack:
        base = stack.enter_context(driver(PLAIN, args.cpu))
        if args.stage == "reference":
            refs = check_corpus(base, {}, None)
            if args.save:
                with args.save.open("x", encoding="utf-8") as out:
                    for label, values in refs.items():
                        print(json.dumps([label, values]), file=out)
            return
        names = ("greedy-sanitize",) if sanitize else IMAGES
        variants = {
            image: stack.enter_context(driver(image, args.cpu)) for image in names
        }
        run = variants[names[0]]
        control(base, run)
        boundaries(base, run)
        if args.stage != "boundaries":
            check_corpus(base, variants, run)
    if args.stage == "check":
        for image in (PLAIN, *IMAGES):
            invalid(image, args.cpu)


if __name__ == "__main__":
    main()
