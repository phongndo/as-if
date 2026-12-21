"""Reproduce the worst-case center-seed gap on the restricted BF16 domain."""

import argparse
import hashlib
import random
import struct
import subprocess
import tempfile
from pathlib import Path

import checkpoint
import compare_projection
import head_cases
import readout
import screen


def execute(binary, spec, vectors):
    data = subprocess.check_output(
        [binary, spec.path, "--first"], input=screen.frame(spec, vectors)
    )
    offset = 0
    for _ in vectors:
        floor, winner, count, live, low, high = struct.unpack_from(
            "<QQQQQq", data, offset
        )
        offset += 48
        if not count <= live <= spec.shape[0]:
            raise ValueError("bad probe count")
        ids = struct.unpack_from(f"<{count}Q", data, offset)
        offset += 8 * count
        yield floor, winner, low + (high << 64), live, list(ids)
    if offset != len(data):
        raise ValueError("unexpected trailing search bytes")


def gap(folder, binary, rows, width):
    path = folder / "gap"
    pad = bytes(2 * (width - 2))
    # Values in units 2^-48. Query (4,1); first rows (254,1);
    # final row (256,0). Both weight scales are 2.
    x = screen.encode((0x2880, 0x2780)) + pad
    miss = screen.encode((0x2B7E, 0x2780)) + pad
    win = screen.encode((0x2B80, 0)) + pad
    path.write_bytes(miss * (rows - 1) + win)
    spec = checkpoint.Tensor(path, 0, 2 * rows * width, (rows, width))
    (out,) = screen.infer(binary, spec, [x])
    ids, score, lo, hi = out
    expected = [1017] * (rows - 1) + [1024]
    if (
        ids != (0, rows - 1, rows)
        or score != 1024
        or lo != [1013] * (rows - 1) + [1006]
        or hi != [1023] * (rows - 1) + [1026]
    ):
        raise ValueError("unexpected center schedule")
    if readout.exact(spec, x, screen.ORACLE) != [v << 170 for v in expected]:
        raise ValueError("unexpected exact scores")
    _, cpu, asked, uniform = compare_projection.schedule(
        lo, hi, expected, rows - 1, rows
    )
    if len(cpu) != rows or asked != [rows - 1] or len(uniform) != rows:
        raise ValueError("expected a single adaptive query")
    print("gap", binary, rows, width, ids, score, "mandatory", asked)
    if list(execute(binary, spec, [x])) != [(0, rows - 1, 1024, rows, [rows - 1])]:
        raise ValueError("unnecessary exact probes")


def stress(folder, binary):
    rng = random.Random(1742)
    path = folder / "stress"
    checked = 0
    for m in (1, 2, 3, 4, 7, 8, 15, 16, 17, 127, 128, 129):
        n = rng.choice((2, 7, 32, 33))
        pool = [0, 0x8000, 0x2780, 0xA780, 0x2880, 0x2B7E, 0x2B80, 0x3F80, 0xBF80]

        def row(pool=pool, n=n):
            return [rng.choice(pool) for _ in range(n)]

        rows = [row() for _ in range(m)]
        rows[-1] = rows[0]
        path.write_bytes(b"".join(screen.encode(a) for a in rows))
        spec = checkpoint.Tensor(path, 0, m * n * 2, (m, n))
        x = [[0] * n, [0x4300] * n, [0xC300] * n] + [row() for _ in range(11)]
        vectors = [screen.encode(q) for q in x]
        for q, actual, intervals in zip(
            x,
            execute(binary, spec, vectors),
            screen.infer(screen.CONTROL, spec, vectors),
            strict=True,
        ):
            lo, hi = intervals[2:]
            screen.bounds(rows, q, intervals)
            exact = [
                screen.direct(r, list(map(screen.integer, q))) >> 170 for r in rows
            ]
            ids = range(m)
            winner = max(ids, key=exact.__getitem__)
            floor = max(ids, key=lo.__getitem__)
            _, _, asked, uniform = compare_projection.schedule(
                lo, hi, exact, winner, sum(y >= lo[floor] for y in hi)
            )
            if actual != (floor, winner, exact[winner], len(uniform), asked):
                raise ValueError(("nonminimal trace", actual, asked))
            checked += 1
    print("validated schedules", binary, checked)


def real(base, folder, triplets):
    name = "model-00005-of-00005.safetensors"
    root = checkpoint.prepare("8B", base, only=name)
    ((tensor, spec),) = checkpoint.header(root / name)
    if tensor != "lm_head.weight" or spec.shape != (151936, 4096):
        raise ValueError("wrong output tensor")
    cases = screen.inputs(folder)
    vectors = [words for _, words, _ in cases]
    actual = list(execute(screen.BIN, spec, vectors))
    if actual != list(execute(screen.CONTROL, spec, vectors)):
        raise ValueError("different probe identities")
    n = spec.shape[0]
    with triplets.open("rb") as f:
        records = head_cases.commitments(head_cases.REAL)
        for (label, _, winner), trace, record in zip(
            cases, actual, records, strict=True
        ):
            data = f.read(48 * n)
            if (
                record[0] != label
                or record[1] != winner
                or len(data) != 48 * n
                or hashlib.sha256(data).hexdigest() != record[3]
            ):
                raise ValueError("different row reference")
            lo, hi, exact = (
                compare_projection.array128(data[k * 16 * n : (k + 1) * 16 * n])
                for k in range(3)
            )
            floor = max(range(n), key=lo.__getitem__)
            _, _, asked, uniform = compare_projection.schedule(
                lo, hi, exact, winner, record[2]
            )
            if trace != (floor, winner, exact[winner], len(uniform), asked):
                raise ValueError(("search mismatch", label, trace))
            print("actual", label, *trace)
        if f.read(1):
            raise ValueError("trailing data")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--full", action="store_true")
    p.add_argument("--real", type=Path, nargs=3, metavar=("BASE", "STATES", "TRIPLETS"))
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        for b in (screen.BIN, screen.CONTROL):
            stress(Path(tmp), b)
            for n, w in [(2, 2), (132, 4096), (151936 if args.full else 19, 2)]:
                gap(Path(tmp), b, n, w)
    if args.real:
        real(*args.real)
