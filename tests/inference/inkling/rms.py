"""Check RMSNorm observations and isolate changes impossible from summation alone."""

import argparse
import re
import struct
import sys
from bisect import bisect_left
from collections import Counter
from pathlib import Path

import capture
import layers
from state import VISITS, require

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "kernels"))
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from tests.kernels.square_mean_ref import (
        EPS,
        INF,
        SIGN,
        product,
        reference,
        rounded,
        units,
    )
else:
    from square_mean_ref import EPS, INF, SIGN, product, reference, rounded, units

PINS = {
    "CPU": "1f0e350ef38076aad96baa44e05cbdb9a89de35330017199cd21bcf06b4b1604",
    "MTL0": "551b18ab89286430a21f284cf1f932a9a321b02b90119ac7e12a1a1d35d5b73b",
}
# Antecedent observations used a different set of graph cuts.
PRIOR = {
    "CPU": "285f830d54914558f85b1bca77c17b2d1e4dff99e7c3e274ebb2f6cc0e1777ae",
    "MTL0": "2bfe2728f698153ff9d9ec52a2488b50e0700f3519204acef483358b7deb796a",
}
WORDS = range(INF + 1)


def recover(x, y):
    """Intersect exact preimages of the final multiply on [0,+inf).

    Both inputs and outputs must be finite. Positive scaling preserves
    signs, including signed zeros. Endpoints are inclusive.
    """
    require(len(x) == len(y) > 0, "shape")
    lo, hi = 0, INF
    for a, b in zip(x, y, strict=True):
        require(not ((a ^ b) & SIGN), "output sign")
        a, b = a & (SIGN - 1), b & (SIGN - 1)
        require(max(a, b) < INF, "nonfinite")
        if lo + 1 < hi:

            def scaled(w, a=a):
                return product(a, w)

            lo = bisect_left(WORDS, b, lo, hi, key=scaled)
            hi = bisect_left(WORDS, b + 1, lo, hi, key=scaled)
            require(lo < hi, "empty scale interval")
    for s in {lo, hi - 1}:
        require(
            all(product(v, s) == w for v, w in zip(x, y, strict=True)), "wrong scale"
        )
    return lo, hi - 1


def inv(d):
    if d == 0:
        return INF
    if d == INF:
        return 0
    return rounded(1 << 298, units(d))


def exclusion(x, y, d):
    """One lane excludes RN(x * RN(1 / t)) for every t from +0 to +inf."""
    require(0 < x < INF and 0 < y < INF and 0 <= d < INF, "domain")
    require(product(x, inv(d)) > y > product(x, inv(d + 1)), "no strict gap")


def witness(x, y, s):
    """If s skips a reciprocal, demand a stronger one-lane witness too."""
    d = bisect_left(WORDS, -s, key=lambda w: -inv(w))
    if inv(d) == s:
        return None
    for j, (a, b) in enumerate(zip(x, y, strict=True)):
        if 0 < a < INF and product(a, inv(d - 1)) > b > product(a, inv(d)):
            exclusion(a, b, d - 1)
            return j, a, b, d - 1
    raise ValueError("no single positive lane excludes every denominator")


def controls(concats):
    """Q, K, V, FFN control gates for each of the 24 loop visits."""
    require(len(concats) == 96, "control count")
    for i in range(24):
        group = concats[4 * i : 4 * i + 3]
        # The fourth gate controls the FFN. The three attention gates
        # share only the current row, and only on sliding-window layers.
        current = {cur for cur, msg, out in group}
        expect = 3 if i % 6 == 5 else 1
        require(
            len(current) == len({out for _, _, out in group}) == expect, ("control", i)
        )
        require(len({msg for _, msg, _ in group}) == 3, ("messages", i))


def frame(lines, data, device, label, other):
    """Return packed input/output pairs, in each backend's own order."""
    require(len(lines) == 400, "norm count")
    off = 0
    rows = {128: [], 2304: []}
    seen, used, values, gates = set(), set(), [], []
    last = -1
    hist = Counter()
    for i, line in enumerate(lines):
        kind, tag, index, source, result, dev, op, dst, name, w, m, alias, eps = (
            line.split()
        )
        require((kind, tag, index) == ("rms", label, str(i)), line)
        require(dev == dst == device and eps == f"{EPS:08x}", line)
        s, t, n, count = map(int, (source, result, w, m))
        require(0 <= s < t and t > last and s not in used and s not in seen, line)
        used.add(s)
        seen.add(t)
        last = t
        require(
            alias
            == str(
                int(op == "CONCAT" or (op in ("ADD", "GET_ROWS") and device == "CPU"))
            ),
            line,
        )
        if name.startswith("Vcur-"):
            require(op == "RESHAPE" and (n, count) == (128, 8), line)
            slot = int(name[5:])
            values.append(slot)
        else:
            require(re.fullmatch(r"norm(-[0-9]+)?|node_[0-9]+", name), line)
            require(n == 2304 and count == (2 if op == "CONCAT" else 1), line)
        hist[op] += 1
        size = 4 * n * count
        x, y = data[off : off + size], data[off + size : off + 2 * size]
        require(len(x) == len(y) == size, "truncated norm")
        if n == 128:
            require(
                y == other.get((slot, "Vcur")), ("different layer capture", label, slot)
            )
        if op == "CONCAT":
            gates.append((x[: 4 * n], x[4 * n :], y[: 4 * n]))
        rows[n].extend(
            (x[j : j + 4 * n], y[j : j + 4 * n]) for j in range(0, size, 4 * n)
        )
        off += 2 * size
    require(off == len(data), "trailing norm")
    require(tuple(values) == VISITS, "V order")
    require(
        hist
        == {
            "GET_ROWS" if device == "CPU" else "NONE": 1,
            "MUL": 1,
            "RESHAPE": 206,
            "ADD": 96,
            "CONCAT": 96,
        },
        hist,
    )
    controls(gates)
    return rows


def analyze(rows, n):
    counts = Counter(x for x, y in rows)
    require(
        Counter(counts.values())
        == ({1: 384} if n == 128 else {1: 375, 2: 6, 3: 18, 7: 1}),
        "input multiplicities",
    )
    require(len(set(rows)) == len(counts), "different output for repeated input")
    changed = words = worst = 0
    gaps = []
    for i, (raw, result) in enumerate(rows):
        x, y = (struct.unpack(f"<{n}I", buf) for buf in (raw, result))
        lo, hi = recover(x, y)
        require(lo == hi, ("ambiguous", i))
        _, s, z = reference(x)
        if y == z:
            require(s == lo, "inconsistent scale")
            continue
        changed += 1
        gap = witness(x, y, lo)
        if gap:
            gaps.append((i, *gap))
        for a, b in zip(z, y, strict=True):
            words += a != b
            worst = max(worst, abs(capture.ordered(a) - capture.ordered(b)))
    return (changed, words, worst, len(gaps)), gaps


def check(root, engine, export=None):
    device, mask = {"cpu": ("CPU", 32767), "metal": ("MTL0", 31999)}[engine]

    def load(i):
        return capture.Run(root / f"ink-{engine}{i}", device)

    prior, run, repeat = map(load, (20, 24, 25))
    require(
        prior.pin == PRIOR[device] and run.pin == repeat.pin == PINS[device],
        "measurement identity",
    )
    for trial in (run, repeat):
        for mode in ("plain", "plan", "tap"):
            trial.same(mode, prior, "left")
    lines = run.lines("rms")
    require(len(lines) == 800, "repeated step")
    for j in range(2):
        d = f"d{j}"
        other = layers.read(prior.directory, prior.rows, "left-" + d, device, mask)
        groups = frame(
            lines[j * 400 : (j + 1) * 400],
            run.raw(f"tap-{d}.rms"),
            device,
            "tap-" + d,
            other,
        )
        for n in (2304, 128):
            rows = groups[n]
            summary, gaps = analyze(rows, n)
            expect = (
                ((139, 298698, 3, 23), (122, 13801, 3, 51)),
                ((141, 306586, 3, 16), (144, 16212, 3, 60)),
            )
            require(
                summary == ((0, 0, 0, 0) if device == "CPU" else expect[j][n == 128]),
                (device, j, n, summary),
            )
            if engine == "metal" and j == 0:
                require(
                    gaps[0]
                    == (
                        (7, 3, 0x3E597068, 0x3EB320FE, 0x3F1B6013)
                        if n == 2304
                        else (1, 0, 0x3FD39FB6, 0x3F22A6A9, 0x40268A2B)
                    ),
                    "witness",
                )
            print(
                device,
                d,
                n,
                len(rows),
                "rows, changed rows/words, max steps, reciprocal gaps",
                *summary,
            )
            if export:
                stem = export / f"{engine}{j}-{n}"
                for role, parts in zip(
                    ("in", "out"), zip(*rows, strict=True), strict=True
                ):
                    with Path(f"{stem}-{role}.bin").open("xb") as f:
                        f.write(b"".join(parts))
                with Path(f"{stem}-gaps.txt").open("x") as f:
                    for row, col, a, b, den in gaps:
                        print(row, col, f"{a:08x}", f"{b:08x}", f"{den:08x}", file=f)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    if args.export:
        args.export.mkdir(mode=0o700)
    for engine in ("cpu", "metal"):
        check(args.root, engine, args.export)
