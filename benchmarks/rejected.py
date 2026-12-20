"""A rejected speculative suffix can change a later greedy choice."""

import argparse
import hashlib
import os
import struct
import subprocess
import sys
from contextlib import contextmanager
from dataclasses import dataclass

from greedy import (
    PLAIN,
    SERIAL,
    STOCK,
    STRIDE,
    VOCAB,
    driver,
    require,
    state_size,
    words,
)
from llama import BIN, MODEL, WEIGHTS
from matrix import greedy
from retained import cells, difference, unchanged
from trial import digest

WIDTHS = (1, 2, 3, 4, 8, 12, 16, 32, 63, 64, 65, 128)
SHORT = "83e602fe12767c67ac6368946d59d2529edf08c2b910458943885241f15961b9"
SWEEP = "f0c6619e8c5db1efdd7a701411e550d55e17511f344693815b61edd7dc270e27"


@dataclass(frozen=True)
class Kept:
    scores: bytes
    trimmed: bytes
    digit: bytes
    third: bytes
    last: bytes
    final: bytes
    ids: tuple

    def describe(self, label, ref):
        f = memoryview(self.digit).cast("f")
        delta = sum(x != y for x, y in zip(self.trimmed, ref.trimmed, strict=True))
        elements = sum(
            x != y
            for a, b in zip(cells(self.trimmed, 2), cells(ref.trimmed, 2), strict=True)
            for x, y in zip(a.cast("H"), b.cast("H"), strict=True)
        )
        bits = memoryview(self.digit).cast("I")
        gap = bits[33] - bits[34]
        require(
            (delta, elements, gap)
            == {
                "rows": (0, 0, -1905),
                "batch": (8458, 7872, 20),
                "tiled": (9589, 8921, 1936),
                "both": (9579, 8910, 2706),
            }[label]
            and difference(self.digit, ref.digit) == (0 if label == "rows" else VOCAB),
            "unexpected differences",
        )
        print(
            f"{label} {self.ids}: trimmed={digest(self.trimmed)} ({delta} bytes, "
            f"{elements} FP16 elements changed), "
            f"scores 33={f[33]:.9f} 34={f[34]:.9f} "
            f"{difference(self.digit, ref.digit)} words changed, "
            f"row={digest(self.digit)} final={digest(self.final)}",
            flush=True,
        )


@contextmanager
def reader(image, cpu, base):
    cmd = ["taskset", "-c", str(cpu), BIN / image, MODEL, str(cpu), "--reject"]
    with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        stdin, stdout = proc.stdin, proc.stdout
        assert stdin is not None and stdout is not None

        def read(n):
            b = stdout.read(n)
            require(len(b) == n, f"{image} short response")
            return b

        def run(mode, n, guess):
            request = words([ord(mode), n, guess])
            stdin.write(request)
            stdin.flush()
            require(read(len(request)) == request, "header")
            require(
                read(STRIDE) == base.logit_bytes and read(state_size(1)) == base.kv,
                "initial prompt changed",
            )
            rows, full = read(n * STRIDE), read(state_size(1 + n))
            kept = Kept(
                rows[:STRIDE],
                read(state_size(2)),
                read(STRIDE),
                read(state_size(3)),
                read(STRIDE),
                read(state_size(4)),
                struct.unpack("<4I", read(16)),
            )
            unchanged(base.kv, kept.trimmed, 1, 2)
            unchanged(kept.trimmed, full, 2, n + 1)
            unchanged(kept.trimmed, kept.third, 2, 3)
            unchanged(kept.third, kept.final, 3, 4)
            require(
                guess != 216
                and kept.ids[:3] == (83, 28, 216)
                and kept.ids[2:]
                == (next(greedy(kept.scores)), next(greedy(kept.digit))),
                "retained decisions",
            )
            return kept, digest(rows + full)

        try:
            yield run
            stdin.close()
            require(
                not stdout.read(1) and proc.wait() == 0,
                f"{image}: trailing data or failure",
            )
        finally:
            if proc.poll() is None:
                proc.kill()


def category(mode, n):
    batched = mode in "03" and n > 1
    tiled = mode in "01" and n >= 64
    return ("rows", "batch", "tiled", "both")[int(batched) + 2 * int(tiled)]


def invalid(image, cpu):
    good = words([ord("0"), 2, 28])
    bad = [good[:-1], words([ord("X"), 2, 28]), words([ord("0") + 256, 2, 28])]
    bad.extend(
        words([ord("0"), n, guess])
        for n, guess in [(0, 28), (129, 28), (2, 216), (2, VOCAB), (2, 0xFFFFFFFF)]
    )
    if image == "retained-plain":
        bad.extend(words([ord(mode), 2, 28]) for mode in "123U")
    for data in bad:
        p = subprocess.run(
            ["taskset", "-c", str(cpu), BIN / image, MODEL, str(cpu), "--reject"],
            check=False,
            input=data,
            timeout=15,
            capture_output=True,
        )
        require(
            p.returncode == 2 and not p.stdout,
            f"{image}: malformed request {data.hex()}",
        )
    print(f"{image}: {len(bad)} malformed rejection controls refused", flush=True)


def check(base, hooked, single, cpu, image, sweep):
    refs = [base((0, "c"), SERIAL, i) for i in range(4)]
    initial, first, second, final = refs
    require(
        initial.prefix == (83,)
        and final.generated == (28, 216, 34)
        and final.text == b", 2",
        "sequential generation",
    )
    require(
        digest(final.observation())
        == "80a712bdf9757b439b05f6afe82bd0f33d6e47ad11367768266c5c2d445c81ad",
        "sequential observation",
    )
    base((0, "c"), STOCK, 3, reference=final)
    # In this control two consecutive verification calls include guesses.
    repeated = hooked((0, "c"), ("0", "B", 2), 3)
    require(
        repeated.generated == final.generated
        and repeated.logit_bytes != final.logit_bytes
        and repeated.trace == (((28, 28), 1), ((216, 216), 1), ((34,), 1)),
        "second rollback control",
    )
    for mode in "2U":
        hooked((0, "c"), (mode, "B", 2), 3, audit=True, reference=final)
        once = hooked(
            (0, "c"), (mode, "F", 2), 3, audit=True, guesses=[28], reference=final
        )
        require(
            once.trace == (((28, 28), 1), ((216,), 1), ((34,), 1)), "one rejected guess"
        )
    ref = Kept(
        bytes(first.logit_bytes[-STRIDE:]),
        bytes(first.kv),
        bytes(second.logit_bytes[-STRIDE:]),
        bytes(second.kv),
        bytes(final.logit_bytes[-STRIDE:]),
        bytes(final.kv),
        (83, 28, 216, 34),
    )
    expected = {"rows": ref}
    ref.describe("rows", ref)
    hashes = hashlib.sha256()
    calls = tokens = 0
    with (
        reader("retained-plain", cpu, initial) as plain,
        reader(image, cpu, initial) as run,
    ):
        # Vary width holding the rejected value fixed, then vary the
        # rejected value at the shortest width and around the attention cut.
        plan = [(i, 28) for i in (range(1, 129) if sweep else WIDTHS)]
        plan.extend((i, v) for i in (2, 63, 64) for v in (0, 4445, 49151))
        for n, guess in plan:
            serial, sequential = plain("S", n, guess)
            stock, batched = plain("0", n, guess)
            require(serial == ref, "serial rollback")
            for mode in "0123U":
                kept, full = run(mode, n, guess)
                label = category(mode, n)
                if label not in expected:
                    require(
                        kept not in expected.values(), f"unexpected identity of {label}"
                    )
                    expected[label] = kept
                    kept.describe(label, ref)
                require(
                    kept == expected[label],
                    f"changed {label} at {mode} width={n}, guess={guess}",
                )
                require(
                    kept.ids[-1] == (34 if label == "rows" else 33),
                    "third generated ID",
                )
                if mode == "0":
                    require((kept, full) == (stock, batched), "plain batch")
                if label == "rows":
                    require(full == sequential, "rejected branch differs from serial")
                if label == category("0", n):
                    require(full == batched, "rejected branch differs from stock")
                hashes.update(words([ord(mode), n, guess, *kept.ids]))
                hashes.update(bytes.fromhex(full))
                for data in (
                    kept.scores,
                    kept.trimmed,
                    kept.digit,
                    kept.third,
                    kept.last,
                    kept.final,
                ):
                    hashes.update(data)
                calls += 1
                tokens += n
    require(len(expected) == 4, "missing path")
    require(
        expected["batch"].scores == repeated.logit_bytes[STRIDE : 2 * STRIDE],
        "repeated guess from the original verifier",
    )
    # Same control in the regular generation loop, no interposition,
    # intermediate snapshots, second context, or forced continuation IDs.
    single((0, "c"), ("0", "F", 1), 3, reference=final)
    for guesses in ([0], [28], [4445], [49151], [28, 28], [4445, 49151]):
        r = single((0, "c"), ("0", "F", len(guesses) + 1), 3, guesses=guesses)
        kept = expected["batch"]
        require(
            r.prefix == (83,)
            and r.generated == kept.ids[1:]
            and r.text == b", 1"
            and r.trace == (((28, *guesses), 1), ((216,), 1), ((33,), 1))
            and r.logit_bytes
            == bytes(initial.logit_bytes) + kept.scores + kept.digit + kept.last
            and r.kv == kept.final,
            "uninterrupted generation",
        )
    require(
        digest(r.observation())
        == "65a2d30734d270851a41f2b98f6dee435bbd8072e410e7a87ef8b99ae4081458"
        and digest(repeated.observation())
        == "7251666432c593bb7ca57532da6c7d4288059ce15b763d4c82794caa94844b15",
        "rejection control changed",
    )
    print(
        f"uninterrupted generation: {digest(r.observation())}, "
        f"two rejections: {digest(repeated.observation())}",
        flush=True,
    )
    print(
        f"{len(plan)} cases, {2 * len(plan)} independent and {calls} hooked calls, "
        f"{tokens} hooked proposal rows, {hashes.hexdigest()}",
        flush=True,
    )
    require(
        hashes.hexdigest() == (SWEEP if sweep else SHORT), "changed rejection sweep"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpu", type=int, default=11)
    parser.add_argument("--controller", type=int, default=6)
    parser.add_argument("--sanitize", action="store_true")
    stage = parser.add_mutually_exclusive_group()
    stage.add_argument("--sweep", action="store_true")
    stage.add_argument(
        "--emit", action="store_true", help="observations for the Lean checker"
    )
    args = parser.parse_args()
    os.sched_setaffinity(0, {args.controller})
    require(digest(MODEL.read_bytes()) == WEIGHTS, "wrong weights")
    ext = "-sanitize" if args.sanitize else ""
    if args.emit:
        plan = [(m, 2) for m in "S02U"] + [(m, 64) for m in "013U"]
        data = b"".join(words([ord(m), n, 28]) for m, n in plan)
        result = subprocess.check_output(
            [
                "taskset",
                "-c",
                str(args.cpu),
                BIN / ("retained" + ext),
                MODEL,
                str(args.cpu),
                "--reject",
            ],
            input=data,
        )
        require(
            digest(result)
            == "6ae6e7b67c062140895b46f5a3e29731abf59c29060591e18dcf680d63bc48d7",
            "rollback stream",
        )
        sys.stdout.buffer.write(result)
        return
    with (
        driver(PLAIN, args.cpu) as base,
        driver("greedy" + ext, args.cpu) as hooked,
        driver("greedy-reject", args.cpu) as single,
    ):
        check(base, hooked, single, args.cpu, "retained" + ext, args.sweep)
    if not args.sweep:
        invalid("retained" + ext, args.cpu)
        if not args.sanitize:
            invalid("retained-plain", args.cpu)


if __name__ == "__main__":
    main()
