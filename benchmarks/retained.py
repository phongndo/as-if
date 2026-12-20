"""Isolate prefix-state and current-call effects at a forced token boundary."""

import argparse
import hashlib
import lzma
import math
import os
import struct
import subprocess
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path

from greedy import (
    PLAIN,
    SERIAL,
    STOCK,
    STRIDE,
    VOCAB,
    check_state,
    driver,
    require,
    state_size,
    words,
)
from greedy_inputs import ARMS
from llama import BIN, MODEL, WEIGHTS
from llama import driver as teacher
from matrix import greedy
from trial import digest

SHORT = "c47603bb5a3df3fec6863fcc9f24ed32636aa4b421ffa0e9acd5db3a4d2de6f1"
SWAP = "def9a70cfca9e4d395b69e68545393ab7ae04914b366014b01221a7d1730e754"
CROSS = "1bbdf0346c013b02114154710de6b6db28ea85a0fe172cdc40f59d374b300ea7"
SEVEN = "0407c7f63a2522aa228ed62ca34848909715aba65c5a6717ab264e6cc8d2af67"
WRITERS = (
    "2011f23d1667d3df45be84010dcd15c9a36155fb2b77c5d86a3d84ef2065be40",
    "32749b52b41a7525304f0bf254b9837ef51be72bb55a046d413412704a6f9ed0",
)
GENERATED = (
    "9519210b8714c8e5d6bed7073614d87a61cbe480435a2f84ae21541200407fa1",
    "45b63ca19fe23746621ed6958962f32de972a6f158805cda00fa3b187a0543dd",
)
DECISIONS = {
    29: [
        3,
        4,
        8,
        9,
        10,
        11,
        12,
        13,
        14,
        15,
        17,
        19,
        20,
        21,
        22,
        25,
        26,
        27,
        28,
        29,
        30,
        31,
        32,
        33,
        34,
        36,
        37,
        38,
        39,
        40,
    ],
    11: [
        3,
        5,
        8,
        11,
        12,
        16,
        17,
        18,
        25,
        26,
        29,
        30,
        31,
        32,
        33,
        36,
        37,
        38,
        39,
        40,
        41,
        42,
    ],
}


def cells(kv, n):
    check_state(kv, n)
    off = 32 + 12 * n
    for _ in range(60):
        off += 12
        yield memoryview(kv)[off : off + 384 * n]
        off += 384 * n
    require(off == len(kv), "extra KV data")


def unchanged(before, after, cut, n):
    for i, (a, b) in enumerate(zip(cells(before, cut), cells(after, n), strict=True)):
        require(a == b[: len(a)], f"overwritten prefix, array {i}")


@dataclass(frozen=True)
class Result:
    prompt: bytes
    logits: bytes
    kv: bytes
    final: bytes

    def prefix(self):
        return self.prompt, self.kv

    def after(self):
        return self.logits, self.final


@contextmanager
def process(name, cpu):
    args = ["taskset", "-c", str(cpu), BIN / name, MODEL, str(cpu)]
    with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        stdin, stdout = proc.stdin, proc.stdout
        assert stdin is not None and stdout is not None

        def read(n):
            data = stdout.read(n)
            require(len(data) == n, f"truncated {name} reply")
            return data

        def run(modes, raw, cut):
            first, second = modes
            n = len(raw) // 4
            require(
                len(raw) == n * 4 and 1 <= cut <= 128 and 1 <= n - cut <= 128, "input"
            )
            data = words([ord(first), ord(second), cut, n - cut]) + raw
            stdin.write(data)
            stdin.flush()
            require(read(len(data)) == data, "different tokens or mode")
            r = Result(
                read(STRIDE),
                read(STRIDE * (n - cut)),
                read(state_size(cut)),
                read(state_size(n)),
            )
            unchanged(r.kv, r.final, cut, n)
            return r

        try:
            yield run
            stdin.close()
            require(
                not stdout.read(1) and proc.wait() == 0,
                f"{name}: trailing data or failure",
            )
        finally:
            if proc.poll() is None:
                proc.kill()


def difference(a, b):
    require(len(a) == len(b), "length")
    return sum(x != y for x, y in zip(memoryview(a).cast("I"), memoryview(b).cast("I")))


def describe(r):
    top = next(greedy(r.logits[-STRIDE:]))
    return (
        f"{next(greedy(r.prompt))} → {top} prefix={digest(r.kv)} "
        f"readout={digest(r.logits[-STRIDE:])} state={digest(r.final)}"
    )


def scan(run, seed, raw, rows):
    n = len(raw) // 4
    expected = list(greedy(rows))
    pairs = (2049, 3711) if seed == 29 else (5972, 4445)
    disagreements = 0
    for cut in range(1, n):
        r = run("0U", raw, cut)
        choices = [
            (j, x, y)
            for j, (x, y) in enumerate(
                zip(expected[cut:], greedy(r.logits), strict=True), cut
            )
            if x != y
        ]
        witness = [(6, 416, 963)] if seed == 11 and cut == 5 else []
        if cut in DECISIONS[seed]:
            witness.append((n - 1, *pairs))
        require(choices == witness, f"unexpected decisions {seed} cut={cut}: {choices}")
        disagreements += len(choices)
    print(
        f"seed={seed}: {n - 1} splits, {len(DECISIONS[seed])} changed final choices, "
        f"{disagreements} changes in all suffix rows",
        flush=True,
    )


def check(run, stock, independent, seed, raw, rows, cut, hashes):
    n = len(raw) // 4
    text = tuple(memoryview(raw).cast("I"))
    prompt = (2, text[:cut])
    refs = {
        a: independent(prompt, policy, 0) for a, policy in (("0", STOCK), ("S", SERIAL))
    }
    whole = independent((2, text), SERIAL, 0)
    require(
        rows[-STRIDE:] == whole.logit_bytes
        and rows[(cut - 1) * STRIDE : cut * STRIDE] == refs["S"].logit_bytes,
        "teacher disagreement",
    )
    cross = {}
    print(f"seed={seed} total={n} cut={cut} tokens={digest(raw)}")
    for a in "S0":
        for b in "S0":
            direct = stock(a + b, raw, cut)
            require(
                direct.prefix() == (refs[a].logit_bytes, refs[a].kv), "wrong prefix"
            )
            cross[a + b] = direct
            print(f"{a + b} {describe(direct)}")
    require(
        cross["SS"].after() == (rows[cut * STRIDE :], whole.kv), "serial composition"
    )
    for a in "S02U":
        for b in "S02U":
            r = run(a + b, raw, cut)
            expected = cross[("0" if a == "0" else "S") + ("0" if b == "0" else "S")]
            require(r == expected, f"changed prefix, tail or cache: {a + b}")
            hashes.update(words([seed, cut, ord(a), ord(b)]))
            for data in (raw, r.prompt, r.logits, r.kv, r.final):
                hashes.update(data)
    for x, y, label in (
        ("SS", "0S", "prior"),
        ("S0", "00", "prior"),
        ("SS", "S0", "current"),
        ("0S", "00", "current"),
    ):
        left, right = cross[x], cross[y]
        if label == "prior":
            require((cut == 1) == (left.kv == right.kv), "prefix identity")
        else:
            require(left.prefix() == right.prefix(), "prefix depends on future")
            if n - cut == 1:
                require(left == right, "same one-token call")
        choices = [
            (i, a, b)
            for i, (a, b) in enumerate(
                zip(greedy(left.logits), greedy(right.logits), strict=True), cut
            )
            if a != b
        ]
        print(
            f"{label} {x} {y}: {difference(left.logits, right.logits)} "
            f"changed words of {VOCAB * (n - cut)}, decisions {choices}"
        )
        for i, a, b in choices:
            for k, r in ((x, left), (y, right)):
                at = (i - cut) * STRIDE
                scores = memoryview(r.logits)[at : at + STRIDE].cast("f")
                print(f"  {k} {i}: {a}={scores[a]} {b}={scores[b]}")
    print(flush=True)
    return cross


def invoke(name, cpu, arg):
    return subprocess.check_output(
        ["taskset", "-c", str(cpu), BIN / name, MODEL, str(cpu), arg]
    )


def short(run, stock, independent, hooked, image, cpu):
    """The suffix is a genuine greedy decision in both executions."""
    direct = {}
    prompt = (0, "A train")
    for mode, arm, outputs in (
        ("S", SERIAL, (314, 216, 33, 32)),
        ("0", STOCK, (314, 4138, 418, 253)),
    ):
        a = independent(prompt, arm, 0)
        b = independent(prompt, arm, 1)
        c = independent(prompt, arm, 4)
        require(
            a.prefix == (49, 4445) == b.prefix == c.prefix
            and b.generated == (314,)
            and b.text == b" is"
            and c.generated == outputs,
            "two-token prompt",
        )
        require(
            b.logit_bytes == c.logit_bytes[: 2 * STRIDE]
            and a.logit_bytes == b.logit_bytes[:STRIDE],
            "prompt depends on budget",
        )
        side = int(mode == "0")
        require(
            digest(c.observation()) == GENERATED[side], "four-token trajectory changed"
        )
        for policy in (
            (STOCK,) if side else (SERIAL, ARMS["rows"], ARMS["plain"], ARMS["adjust"])
        ):
            hooked(prompt, policy, 4, audit=policy[0] in "2U", reference=c)
        r = Result(
            bytes(a.logit_bytes),
            bytes(b.logit_bytes[STRIDE:]),
            bytes(a.kv),
            bytes(b.kv),
        )
        require(digest(r.kv) == WRITERS[side], "wrong two-token snapshot")
        direct[mode] = r
        print(f"A train: {mode} {c.generated} {c.text!r}, {describe(r)}")
    raw = words([49, 4445, 314])
    for f, modes in ((stock, "S0"), (run, "S0123U")):
        for a in modes:
            for b in modes:
                require(
                    f(a + b, raw, 2) == direct["0" if a in "03" else "S"],
                    "restore after A train",
                )
    s, t = direct["S"], direct["0"]
    require(
        difference(s.logits, t.logits) == difference(s.prompt, t.prompt) == VOCAB
        and sum(a != b for a, b in zip(s.kv, t.kv)) == 17488,
        "different negative control",
    )
    data = invoke("retained-plain", cpu, "--one")
    require(invoke(image, cpu, "--one") == data, "interposer changed key diagnostic")
    n, m = state_size(2), state_size(3)
    size = n + STRIDE + m
    require(len(data) == 6 * size, "single-key response")
    for i, (base, mix, choice) in enumerate(
        (
            (s, 0, 216),
            (s, 1, 4138),
            (t, 0, 4138),
            (t, 1, 216),
            (t, 0, 4138),
            (s, 0, 216),
        )
    ):
        at = i * size
        kv, scores, final = (
            data[at : at + n],
            data[at + n : at + n + STRIDE],
            data[at + n + STRIDE : at + size],
        )
        unchanged(kv, final, 2, 3)
        expect = bytearray(base.kv)
        expect[5476] ^= mix
        require(
            kv == expect and next(greedy(scores)) == choice, "changed key or choice"
        )
        require(
            mix or (scores, final) == base.after(), "baseline changed after restore"
        )
        if mix:
            # Look at just the newly appended position in the 30 K and 30 V arrays.
            delta = [
                sum(x != y for x, y in zip(a[768:].cast("H"), b[768:].cast("H")))
                for a, b in zip(cells(base.final, 3), cells(final, 3), strict=True)
            ]
            require(
                [j % 30 >= 7 for j in range(60)] == [bool(x) for x in delta],
                "expected changes starting in layer 7",
            )
            require(
                (sum(delta), difference(scores, base.logits))
                == ((7866, VOCAB) if i == 1 else (8153, VOCAB - 1)),
                "changed readout",
            )
        f = memoryview(scores).cast("f")
        print(
            f"key test {i}: {kv[5476:5478][::-1].hex()} {f[216]:.9f} {f[4138]:.9f} → {choice}"
        )
    require(digest(data) == SHORT, "key, logits or final state changed")
    print(
        f"two writers, identical next token, 40 cross checks; single-bit stream {SHORT}"
    )


def swaps(data):
    """Two ordinary snapshots, then one record per unequal FP16 pair in each direction."""
    n = state_size(2)
    states = data[:n], data[n : 2 * n]
    for kv, want in zip(states, WRITERS):
        check_state(kv, 2)
        require(digest(kv) == want, "swap prefix")
    indices = []
    for i, (a, b) in enumerate(zip(*(cells(kv, 2) for kv in states), strict=True)):
        for j, (x, y) in enumerate(zip(a.cast("H"), b.cast("H"))):
            if x != y:
                indices.append((68 + i * 780 + j * 2, x, y))
    require(len(indices) == 16510, "wrong number of unequal FP16 elements")
    require(len(data) == 2 * n + 2 * len(indices) * 28, "wrong swap stream size")
    records = struct.iter_unpack("<5Iff", data[2 * n :])
    changed = [set(), set()]
    for side, normal in enumerate((216, 4138)):
        for offset, x, y in indices:
            s, i, a, b, best, space, moving = next(records)
            require(
                (s, i, a, b) == (side, offset, *((y, x) if side else (x, y))),
                "swap order",
            )
            require(
                math.isfinite(space)
                and math.isfinite(moving)
                and space != moving
                and best == (216 if space > moving else 4138),
                "reported maximum",
            )
            if best != normal:
                changed[side].add(i)
    require(next(records, None) is None, "trailing swaps")
    for label, match, want in (
        ("all", lambda _: True, (16510, 2011, 3357, 551)),
        ("one-bit", lambda z: z.bit_count() == 1, (3743, 374, 645, 90)),
        ("lowest-bit", lambda z: z == 1, (1687, 144, 242, 35)),
    ):
        offsets = {i for i, x, y in indices if match(x ^ y)}
        both = offsets.intersection(*changed)
        counts = (len(offsets), *(len(offsets & z) for z in changed), len(both))
        require(counts == want and 5476 in both, "swap counts or one-bit witness")
        if label == "lowest-bit":
            require(min(both) == 5476, "earliest bidirectional lowest-bit change")
        print(label, "offsets, changed serial, stock, both:", *counts)
    for side, changes in enumerate(changed):
        keys = sum(i < 56 + 780 * 30 for i in changes)
        require(keys == (970, 1608)[side], "key interventions")
        print(f"side={side}: changed by {keys} keys, {len(changes) - keys} values")
    require(digest(data) == SWAP, "swap scores or decisions changed")
    print(f"single-element replacements: {digest(data)}")


def invalid(name, cpu):
    s = ord("S")
    good = words([s, s, 1, 1, 49, 4445])
    requests = [good[:15], good[:-1]]
    for i, v in (
        (0, ord("X")),
        (1, ord("X")),
        (2, 0),
        (3, 0),
        (2, 129),
        (3, 129),
        (4, VOCAB),
        (5, 0xFFFFFFFF),
    ):
        requests.append(good[: 4 * i] + words([v]) + good[4 * i + 4 :])
    if name == "retained-plain":
        requests.extend(
            [words([ord("2")]) + good[4:], good[:4] + words([ord("U")]) + good[8:]]
        )
    for data in requests:
        rc = subprocess.run(
            ["taskset", "-c", str(cpu), BIN / name, MODEL, str(cpu)],
            check=False,
            input=data,
            capture_output=True,
            timeout=15,
        )
        require(
            rc.returncode == 2 and not rc.stdout,
            f"{name}: malformed request {data.hex()}",
        )
    for arg, status in (("-1", 2), ("x", 2), (str(cpu ^ 1), 1)):
        rc = subprocess.run(
            ["taskset", "-c", str(cpu), BIN / name, "/dev/null", arg],
            check=False,
            input=b"",
            capture_output=True,
            timeout=10,
        )
        require(
            rc.returncode == status
            and not rc.stdout
            and (status != 1 or b"inference CPU pin" in rc.stderr),
            f"{name}: monitor",
        )
    print(f"{name}: {len(requests) + 3} invalid controls rejected")


def seven(run, stock, independent, raw, rows):
    hashes = hashlib.sha256()
    require(
        raw[:28] == words([20732, 18960, 1699, 260, 8690, 28, 392]), "seven token input"
    )
    cross = check(run, stock, independent, 11, raw[:28], rows[: 7 * STRIDE], 5, hashes)
    for modes, r in cross.items():
        require(
            tuple(greedy(r.prompt)) == (28,)
            and tuple(greedy(r.logits)) == (284, 963 if modes == "0S" else 416),
            "changed seven-token control",
        )
    require(hashes.hexdigest() == SEVEN, "changed seven-token comparison")
    print(f"seven-token comparison: {SEVEN}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpu", type=int, default=11)
    parser.add_argument("--controller", type=int, default=6)
    stage = parser.add_mutually_exclusive_group()
    stage.add_argument(
        "--scan", action="store_true", help="all splits of the two longer inputs"
    )
    stage.add_argument(
        "--short", action="store_true", help="only the two-token example"
    )
    stage.add_argument(
        "--swap", action="store_true", help="all differing halfwords in both directions"
    )
    stage.add_argument(
        "--stream", type=Path, help="replay raw or .xz compressed --swap bytes"
    )
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    if args.stream:
        data = args.stream.read_bytes()
        swaps(lzma.decompress(data) if args.stream.suffix == ".xz" else data)
        return
    os.sched_setaffinity(0, {args.controller})
    require(digest(MODEL.read_bytes()) == WEIGHTS, "weights")
    hashes = hashlib.sha256()
    image = "retained-sanitize" if args.sanitize else "retained"
    if args.swap:
        swaps(invoke(image, args.cpu, "--swap"))
        return
    with (
        process(image, args.cpu) as run,
        process("retained-plain", args.cpu) as stock,
        driver(PLAIN, args.cpu) as independent,
    ):
        if not args.scan:
            with driver(
                "greedy-sanitize" if args.sanitize else "greedy", args.cpu
            ) as hooked:
                short(run, stock, independent, hooked, image, args.cpu)
            if args.short:
                return
        for seed, n in ((29, 41), (11, 43)):
            with teacher("smol-all", n, 0, seed, all_logits=True) as (raw, whole):
                _, rows = whole("S")
            if args.scan:
                scan(run, seed, raw, rows)
                continue
            if seed == 11:
                seven(run, stock, independent, raw, rows)
            for cut in (1, 32, n - 2, n - 1):
                check(run, stock, independent, seed, raw, rows, cut, hashes)
        if not args.scan:
            ids = words(list(range(400, 656)))
            require(run("UU", ids, 128) == stock("SS", ids, 128), "128 + 128 capacity")
            print("identical 128 + 128 capacity case")
    if not args.scan:
        require(hashes.hexdigest() == CROSS, "changed cross comparison")
        print(f"crossed prefixes and current paths: {hashes.hexdigest()}")
        invalid(image, args.cpu)
        if not args.sanitize:
            invalid("retained-plain", args.cpu)


if __name__ == "__main__":
    main()
