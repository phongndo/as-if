"""Compare multi-core score rows, retained state and speculative branches."""

import argparse
import hashlib
import os
import subprocess
from contextlib import ExitStack

from greedy import (
    PLAIN,
    SERIAL,
    STOCK,
    STRIDE,
    VOCAB,
    check_state,
    driver,
    require,
    words,
)
from greedy_check import Totals, boundaries, checksum, corpus, key, reference
from greedy_inputs import ARMS, LIMIT, SEEDS, prompt
from greedy_time import fixtures
from llama import BIN, MODEL, WEIGHTS
from llama import driver as unhooked
from matrix import witness
from retained import cells, process
from team import IMAGES, Request, Team, teacher
from trial import digest

REFERENCE = "871f4b8242d46866342b3ccd007af0354747fd5c2dbc8a1976188a9f956d4db5"
TEACHER = "c6db71f04904b6ef9038b9bfd5224468cacb68da46d98e79168db92f8850a0b3"
GREEDY = "f65c1c0b64d2dc8b0fc0e5e847b31c49c5f77566ef6d7fc65a04c47758e499d9"
SHADOW = "f362c1f770f23dd5bd469726df220dfc83fb1a49f41aca599ad3179e22e2eaf7"


def crop(kv, n, cut):
    """Read all 60 FP16 arrays separately. Rebuild the metadata for cut."""
    require(0 < cut <= n, "bad reference cut")
    out = bytearray(words([0xAF143CD8, 0, 1, cut]))
    for i in range(cut):
        out.extend(words([i, 1, 0]))
    out.extend(words([0, 30, 0, 0]))
    for tensor in cells(kv, n):
        out.extend(words([1, 384, 0]))
        out.extend(tensor[: 384 * cut])
    check_state(out, cut)
    return bytes(out)


class Serial:
    """Two unhooked single-thread drivers. One collects every score row;
    another captures the full state and replays an identical continuation
    both in place and in a second context after restoring the prefix."""

    def __init__(self, retained, seed, *, full=False):
        with unhooked("smol-all", 128, 0, seed, all_logits=True) as (raw, run):
            rows = run("S")[1]
        self.raw = raw * 2 if full else raw
        self.n = len(self.raw) // 4
        cut = self.n // 2
        result = retained("SS", self.raw, cut)
        require(
            result.prompt == rows[(cut - 1) * STRIDE : cut * STRIDE], "reference prompt"
        )
        if not full:
            require(result.logits == rows[cut * STRIDE :], "reference continuation")
        self.scores = rows[: cut * STRIDE] + result.logits
        self.kv = result.final
        require(
            crop(self.kv, self.n, cut) == result.kv
            and crop(self.kv, self.n, self.n) == self.kv,
            "reference KV",
        )

    def request(self, prefix, steps, all_rows):
        n = prefix + steps
        require(n <= self.n, "teacher input length")
        req = Request(self.raw[: 4 * n], prefix, all_rows)
        want = self.scores[(n - req.rows) * STRIDE : n * STRIDE] + crop(
            self.kv, self.n, n
        )
        return req, want


def cases(base, retained, seed):
    full = seed == 29
    serial = Serial(retained, seed, full=full)
    for n, steps, all_rows in [
        (64, 0, False),
        (64, 0, True),
        (1, 7, False),
        (16, 4, False),
        (41, 0, False),
        (65, 0, True),
    ]:
        req, want = serial.request(n, steps, all_rows)
        yield req, want, "2RVU"
    if full:
        for n in (1, 2, 3, 4, 5, 7, 11, 31, 32, 41, 62, 63, 66, 127, 128):
            req, want = serial.request(n, 0, True)
            yield req, want, "2RVU"
        req, want = serial.request(128, 128, True)
        yield req, want, "U"
        for n in (2, 41, 64, 128):
            req, want = serial.request(n, 0, True)
            with unhooked("smol-all", n, 0, seed, all_logits=True) as (raw, run):
                batch = run(0)[1]
            with unhooked("smol-stock", n, 0, seed) as (other, run):
                last = run(0)[1]
            t = (2, tuple(memoryview(raw).cast("I")))
            ordinary = base(t, STOCK, 0)
            row = base(t, SERIAL, 0)
            # Stock runs the final four products with one column when only
            # the last row is requested. It has already built the same KV.
            require(
                raw == req.raw == other
                and ordinary.logit_bytes == last != batch[-STRIDE:]
                and row.logit_bytes == want[(n - 1) * STRIDE : n * STRIDE]
                and row.kv == want[n * STRIDE :]
                and batch != want[: n * STRIDE]
                and ordinary.kv != row.kv,
                "reference controls",
            )
            if n == 41:
                witness(raw, last, row.logit_bytes, row.logit_bytes, False)
                witness(raw, batch, want[: n * STRIDE], want[: n * STRIDE], True)
            yield req, batch + ordinary.kv, "0"
            yield req, want, "S"
            yield Request(raw, n, False), last + ordinary.kv, "0"


def teachers(base, retained, names, cpu, counts):
    refs = [case for seed in SEEDS for case in cases(base, retained, seed)]
    hashes = checksum(
        [(digest(req.source()), digest(want), modes) for req, want, modes in refs]
    )
    require(
        len(refs) == 46 and hashes == REFERENCE, "teacher inputs, modes or references"
    )
    print(f"teacher: {len(refs)} cases, reference SHA-256 {hashes}", flush=True)
    for image in names:
        for count in counts:
            team = Team(cpu, count)
            sha = hashlib.sha256()
            scores = states = 0
            with teacher(image, team) as run:
                for i, (req, want, modes) in enumerate(refs):
                    for mode in modes:
                        _, output = run(mode, req)
                        if output != want:
                            byte = next(
                                i
                                for i, (a, b) in enumerate(zip(output, want))
                                if a != b
                            )
                            raise ValueError(
                                f"{image}/{count} case {i} {mode}: byte {byte}"
                            )
                        scores += req.rows * VOCAB
                        states += len(output) - req.rows * STRIDE
                        sha.update(output)
            require(
                len(team.samples) == 145 and sha.hexdigest() == TEACHER,
                "incomplete teacher sweep",
            )
            print(
                f"{image}/{count}: {len(team.samples)} teacher calls, {scores} score words, "
                f"{states} KV bytes, {sha.hexdigest()}",
                flush=True,
            )


def generation(base, names, cpu, counts):
    # Avoid using a batched oracle to validate the effect of rejecting a draft.
    short = base((0, "c"), SERIAL, 3)
    train = base((0, "A train"), SERIAL, 4)
    stock = base((0, "A train"), STOCK, 4)
    require(
        short.generated == (28, 216, 34)
        and train.generated == (314, 216, 33, 32)
        and stock.generated == (314, 4138, 418, 253),
        "decision witnesses",
    )
    saved = fixtures()
    refs = {}
    for group, seed in corpus():
        ref = reference(base, group, seed)
        require(
            checksum(ref.fingerprint()) == checksum(saved[key(group, seed)]),
            "frozen corpus",
        )
        refs[group, seed] = ref
    for image in names:
        for count in counts:
            totals = Totals()
            team = Team(cpu, count)
            with driver(image, cpu, team=team) as run:
                for mode in "2RVU":
                    got = run(
                        (0, "c"),
                        (mode, "F", 2),
                        3,
                        audit=True,
                        guesses=(28,),
                        reference=short,
                    )
                    require(got.trace[0] == ((28, 28), 1), "rejected comma")
                    totals.add(short, got)
                    totals.add(
                        train, run((0, "A train"), (mode, "-", 1), 4, reference=train)
                    )
                totals.add(stock, run((0, "A train"), STOCK, 4, reference=stock))
                for (group, seed), ref in refs.items():
                    p = prompt(group, seed)
                    for arm in ("adjust", "plain", "short", "forced", "tree"):
                        got = run(p, ARMS[arm], LIMIT, reference=ref)
                        totals.add(ref, got)
                    if count == 4:
                        totals.add(
                            ref,
                            run(p, ARMS["adjust"], LIMIT, audit=True, reference=ref),
                        )
                if count == 8:
                    boundaries(base, run)
            require(
                totals.hashes.hexdigest() == (SHADOW if count == 4 else GREEDY),
                "changed greedy observations or branches",
            )
            totals.report(f"{image}/{count}")


def malformed(image, cpu):
    args = ["taskset", "-c", str(cpu), BIN / image, MODEL, str(cpu)]
    for size in ("", "0", "-1", "9", "3x", "65536"):
        p = subprocess.run(
            [*args, size], check=False, input=b"", capture_output=True, timeout=10
        )
        require(p.returncode == 2 and not p.stdout, f"accepted pool size {size!r}")
    good = words([ord("U"), 1, 1, 0, 42])
    invalid = [good[:2], good[:-1], good[:-4] + words([VOCAB])]
    invalid.extend(
        words([mode, all_rows, prefix, steps])
        for mode, all_rows, prefix, steps in [
            (0, 1, 1, 0),
            (ord("U") + 256, 1, 1, 0),
            (ord("X"), 1, 1, 0),
            (85, 2, 1, 0),
            (85, 1, 0, 0),
            (85, 1, 129, 0),
            (85, 1, 1, 129),
        ]
    )
    for raw in invalid:
        p = subprocess.run(
            [*args, "3", "--teacher"],
            check=False,
            input=raw,
            capture_output=True,
            timeout=10,
        )
        require(
            p.returncode == 2 and not p.stdout, f"malformed teacher input {raw.hex()}"
        )
    print(f"{image}: {6 + len(invalid)} malformed controls rejected", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cpu", type=int, default=15)
    p.add_argument("--controller", type=int, default=6)
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--stage", choices=("all", "teacher", "generation"), default="all")
    p.add_argument("--sizes", type=int, nargs="+", default=[1, 2, 3, 4, 5, 6, 7, 8])
    args = p.parse_args()
    require(digest(MODEL.read_bytes()) == WEIGHTS, "weights")
    names = ("team-sanitize",) if args.sanitize else IMAGES
    os.sched_setaffinity(0, {args.controller})
    with ExitStack() as stack:
        base = stack.enter_context(driver(PLAIN, args.cpu))
        if args.stage != "generation":
            retained = stack.enter_context(process("retained-plain", args.cpu))
            teachers(base, retained, names, args.cpu, args.sizes)
            for name in names:
                malformed(name, args.cpu)
        if args.stage != "teacher":
            generation(base, names, args.cpu, args.sizes)


if __name__ == "__main__":
    main()
