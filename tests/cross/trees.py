"""Synthetic BF16 probes of two 4096-term FP32 reduction hypotheses.

The probe construction follows ReductionCover. Predictions use an
independent, sparse accumulator and the integer binary32 oracle.
"""

import argparse
import hashlib
import struct
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path

from binary32 import add

WIDTH = 4096
ROWS = 151936
SIGNED = (0x3F80, 0x33A0, 0xBF80, 0x3340)
POSITIVE = {
    "triple": (0x33A0, 0x3F80, 0x3380),
    "comb": (0x3340, 0x3340, 0x3F80, 0x3380),
    "fork": (0x3300, 0x3300, 0x3F80, 0x33A0),
}
SIGNED_GOAL = {"triple": 0x34000000, "comb": 0x34300000, "fork": 0x34400000}
R = struct.Struct("<8HII")


def require(condition, why):
    if not condition:
        raise ValueError(why)


@dataclass(frozen=True, slots=True)
class Node:
    size: int
    rep: int
    other: int
    children: tuple = ()


def join(a: Node, b: Node):
    return Node(a.size + b.size, a.rep, b.rep, (a, b))


def tip(i):
    return Node(1, i, i)


def schedule(batch):
    def chain(labels):
        it = iter(labels)
        node = tip(next(it))
        for i in it:
            node = join(node, tip(i))
        return node

    if batch == 1:
        sums = [chain(range(i, WIDTH, 32)) for i in range(32)]
        for d in (16, 8, 4, 2, 1):
            sums = [join(sums[i], sums[i + d]) for i in range(d)]
        return sums[0]
    require(batch == 16, "unknown shape")
    a, b, c, d = [
        chain(i + j + k for j in range(0, WIDTH, 32) for k in range(8))
        for i in (0, 8, 16, 24)
    ]
    return join(join(a, b), join(c, d))


def plan(t):
    # Numeric representatives do not require recursion through a long comb.
    pending = [(t, None)]
    seen = set()
    result = []
    while pending:
        node, outside = pending.pop()
        if not node.children:
            require(node.rep not in seen, "repeated column")
            seen.add(node.rep)
            continue
        a, b = node.children
        pending.extend(((b, a.rep), (a, b.rep)))
        if a.size % 2:
            a, b = b, a
        if a.size % 2:
            continue
        if b.size % 2 == 0:
            result.append(("fork", (a.rep, a.other, b.rep, b.other)))
        elif outside is None:
            result.append(("triple", (a.rep, a.other, b.rep)))
        else:
            result.append(("comb", (a.rep, a.other, b.rep, outside)))
    require(seen == set(range(t.size)), "missing column")
    require(len(result) == (t.size - 1) // 2, "wrong query budget")
    return result


def weights(query, signed):
    kind, indices = query
    values = SIGNED[: len(indices)] if signed else POSITIVE[kind]
    require(len(set(indices)) == len(values), "bad support")
    return dict(zip(indices, values, strict=True))


def predict(w, batch):
    a = [0] * 32
    for i, v in sorted(w.items()):
        lane = i % 32 if batch == 1 else (i % 32) // 8
        a[lane] = add(a[lane], v << 16)
    if batch == 16:
        return add(add(a[0], a[1]), add(a[2], a[3]))
    for d in (16, 8, 4, 2, 1):
        for i in range(d):
            if a[i + d]:
                a[i] = add(a[i], a[i + d])
    return a[0]


def fixtures():
    cases = []
    for batch in (1, 16):
        probes = plan(schedule(batch))
        require(len(probes) == 2047, "wrong plan length")
        for signed in (False, True):
            bad = 0
            for q in probes:
                w = weights(q, signed)
                p = predict(w, batch)
                goal = SIGNED_GOAL[q[0]] if signed else 0x3F800002
                require(p == goal, "own prediction")
                other = predict(w, 17 - batch)
                bad += other != goal
                cases.append(w)
            require(bad == (15 if batch == 1 else 2047), "schedule mutation")
            print(
                "probes",
                batch,
                "signed" if signed else "positive",
                len(probes),
                "other_wrong",
                bad,
            )
    for m, x, y in [(0x3380, 0x33800000, 0), (0x33C0, 0x33C00000, 0x34000000)]:
        w = {0: 0x3F80, 1: m, 2: 0xBF80}
        require((predict(w, 1), predict(w, 16)) == (x, y), "split prediction")
        cases.append(w)
    return cases


def controls():
    # If each probe may select a different tree, two wrong schedules can
    # jointly pass. Also duplicate a leaf to violate the read-once hypothesis.
    a, b, c, d, e = map(tip, range(5))
    ab = join(a, b)
    t = join(join(join(ab, c), d), e)
    u = join(join(ab, c), join(d, e))
    v = join(join(join(a, join(b, c)), d), e)

    def evaluate(n, w):
        if not n.children:
            return w.get(n.rep, 0) << 16
        x, y = n.children
        return add(evaluate(x, w), evaluate(y, w))

    for signed in (True, False):
        probes = [weights(q, signed) for q in reversed(plan(t))]
        responses = [[evaluate(n, w) for w in probes] for n in (t, u, v)]
        goal, left, right = responses
        require(
            left != goal and right != goal and [left[0], right[1]] == goal,
            "adaptive control",
        )
        for outside in (False, True):

            def shape(z, outside=outside):
                pair = join(a, z)
                return join(pair, join(c, d)) if outside else join(join(pair, c), d)

            (q,) = plan(shape(b))
            w = weights(q, signed)
            require(
                evaluate(shape(b), w) == evaluate(shape(join(b, b)), w),
                "duplicate control",
            )
    try:
        plan(join(a, a))
    except ValueError:
        return
    raise ValueError("non-tree accepted")


def encode(cases):
    data = bytearray()
    for w in cases:
        keys = list(w)
        require(0 < len(w) <= 4 and min(w) >= 0 and max(w) < WIDTH, "column")
        z = [0] * (4 - len(w))
        data += R.pack(*keys, *z, *w.values(), *z, predict(w, 1), predict(w, 16))
    return bytes(data)


def scaled(word, k):
    """The binary32 word times 2^k, for zero or a normal result."""
    e = (word >> 23) & 255
    if not word & 0x7FFFFFFF:
        return word
    require(0 < e < 255 and 0 < e + k < 255, "scaled range")
    return word + (k << 23)


def verify_c(cases, driver):
    # Feed only one period, before row replication on the GPU. Query j is 2^(7-j)
    # in every column, so a program that reuses one query for another is wrong.
    powers = [7 - j for j in range(16)]
    frame = struct.pack("<QIII", 0, len(cases), WIDTH, 16) + b"".join(
        struct.pack("<H", 0x3F80 + (k << 7)) * WIDTH for k in powers
    )
    with tempfile.NamedTemporaryFile() as w:
        for row in cases:
            buf = bytearray(2 * WIDTH)
            for i, value in row.items():
                struct.pack_into("<H", buf, 2 * i, value)
            w.write(buf)
        w.flush()
        for mode in ("integer", "native"):
            p = subprocess.run(
                [driver, w.name, mode],
                input=frame,
                stdout=subprocess.PIPE,
                check=True,
                timeout=60,
            )
            one, batch = [[predict(r, n) for r in cases] for n in (1, 16)]
            want = b"".join(
                struct.pack("<I", scaled(word, k))
                for words, k in [(one, powers[0]), *((batch, k) for k in powers)]
                for word in words
            )
            require(p.stdout == want, f"{mode} schedule")
            print("verified", mode, len(cases) * 17)


def generate():
    controls()
    rows = fixtures()
    data = encode(rows)
    require(
        hashlib.sha256(data).hexdigest()
        == "3d884d0b38ad079a9a7a80066c833ce7360c0a97139920bd25d83a72df1c5cb6",
        "changed probe sequence",
    )
    print("tree_fixtures", len(rows), len(data), hashlib.sha256(data).hexdigest())
    return rows, data


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--driver", type=Path)
    p.add_argument("--write", type=Path)
    args = p.parse_args()
    rows, data = generate()
    if args.write:
        with args.write.open("xb") as f:
            f.write(data)
    if args.driver:
        verify_c(rows, args.driver)
