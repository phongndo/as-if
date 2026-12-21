"""Check each discarded row, not only the winning ID.

No Python tensor library is needed here. A complete model replay starts with
paths.py --save. Hidden words are bound to the recorded greedy trajectories.
"""

import argparse
import hashlib
import math
import random
import struct
import subprocess
import tempfile
from pathlib import Path

import checkpoint
import readout

ROOT = Path(__file__).parent
BIN = Path("build/head-screen")
CONTROL = Path("build/head-scalar")
ORACLE = Path("build/bf16-readout")


def integer(word):
    single = struct.unpack("<f", struct.pack("<I", word << 16))[0]
    return int(math.ldexp(single, 133))


def encode(a):
    return struct.pack(f"<{len(a)}H", *a)


def direct(row, x):
    return sum(a * integer(b) for a, b in zip(x, row, strict=True))


def frame(spec, vectors):
    return struct.pack("<QIII", spec.start, *spec.shape, len(vectors)) + b"".join(
        vectors
    )


def infer(binary, spec, vectors):
    data = subprocess.check_output(
        [binary, spec.path, "--bounds"], input=frame(spec, vectors)
    )
    rows, _ = spec.shape
    width = 40 + 32 * rows
    if len(data) != width * len(vectors):
        raise ValueError("short guard result")
    for start in range(0, len(data), width):
        ids = struct.unpack_from("<QQQ", data, start)
        words = [
            l + (h << 64)
            for l, h in struct.iter_unpack(
                "<Qq", memoryview(data)[start + 24 : start + width]
            )
        ]
        yield ids, words[0], words[1 : rows + 1], words[rows + 1 :]


def check(values, output):
    (seed, winner, count), score, lower, upper = output
    # The offline oracle uses 2^-266, while the fast path uses 2^-96.
    for i, (lo, v, hi) in enumerate(zip(lower, values, upper, strict=True)):
        if not lo << 170 <= v <= hi << 170:
            raise ValueError(f"bad enclosure at row {i}")
    order = range(len(values))
    if seed != max(order, key=lambda i: lower[i] + upper[i]):
        raise ValueError("wrong seed")
    current = seed
    calls = 1
    for i in order:
        if i != seed and (upper[i] << 170, -i) > (values[current], -current):
            calls += 1
            if (values[i], -i) > (values[current], -current):
                current = i
    if (
        winner != max(order, key=values.__getitem__)
        or score << 170 != values[winner]
        or count != calls
        or winner != current
    ):
        raise ValueError("guard changed the exact winner or replay count")
    return seed, winner, count


def inputs(folder):
    paths = (ROOT / "evidence/paths.txt").read_text().splitlines()
    tasks = []
    for line, record in zip(
        (s for s in paths if s.startswith("top ")),
        (s for s in paths if s.startswith("digests ")),
        strict=True,
    ):
        _, name, plan, step, _, expected, *_ = line.split()
        label = f"{name}-{plan}-{step}"
        raw = (folder / (label + ".hidden")).read_bytes()
        if len(raw) != 8192 or hashlib.sha256(raw).hexdigest() != record.split()[1]:
            raise ValueError(f"unexpected hidden state {label}")
        tasks.append((label, raw, int(expected)))
    if len(tasks) != 16:
        raise ValueError("missing readout")
    return tasks


def replay(base, folder, export=None):
    _, _, tensors = checkpoint.inspect("8B", base)
    spec = tensors["lm_head.weight"]
    tasks = inputs(folder)
    vectors = [raw for _, raw, _ in tasks]
    if export is not None:
        with export.open("xb") as f:
            f.write(frame(spec, vectors))

    def all_results(binary):
        return list(infer(binary, spec, vectors))

    results = all_results(BIN)
    if results != all_results(CONTROL):
        raise ValueError("different scalar intervals")
    print("equal scalar intervals", len(tasks), spec.shape)
    for (name, raw, expected), out in zip(tasks, results, strict=True):
        values = readout.exact(spec, raw, ORACLE)
        seed, winner, visited = check(values, out)
        if winner != expected:
            raise ValueError("different exact path")
        print("decision", name, seed, winner, visited, out[1], flush=True)


def synthetic():
    rng = random.Random(7511)

    def draw(high):
        e = rng.randint(86, high)
        return (rng.randrange(2) << 15) | (e << 7) | rng.randrange(128)

    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "test"
        rejections = flips = 0
        for n in [
            1,
            2,
            3,
            7,
            15,
            16,
            17,
            31,
            32,
            33,
            63,
            64,
            65,
            127,
            128,
            129,
            4095,
            4096,
        ]:

            def uniform(a, n=n):
                return [a] * n

            rows = [uniform(v) for v in (0, 0x8000, 0x2780, 0xA780, 0x3F80, 0xBF80)]
            rows += [[draw(126) for _ in range(n)] for _ in range(9)]
            queries = [[draw(133) for _ in range(n)] for _ in range(3)]
            queries += [uniform(v) for v in (0, 0x2780, 0x4300, 0xC300)]
            if n >= 2:
                # W[0]=(1,0...), W[1]=(1,-2^-48,0...). Their integer
                # projections tie, while the exact winner can be the second.
                rows[0] = [0x3F80] + [0] * (n - 1)
                rows[1] = [0x3F80, 0xA780] + [0] * (n - 2)
                queries.append([0x3F80, 0xBB80] + [0] * (n - 2))
            rows += rows[:2]
            path.write_bytes(b"offset" + b"".join(map(encode, rows)))
            spec = checkpoint.Tensor(path, 6, len(rows) * n * 2, (len(rows), n))
            raw = list(map(encode, queries))
            for x, res, control in zip(
                queries, infer(BIN, spec, raw), infer(CONTROL, spec, raw), strict=True
            ):
                if res != control:
                    raise ValueError("different implementation paths")
                units = list(map(integer, x))
                values = [direct(row, units) for row in rows]
                seed, winner, _ = check(values, res)
                flips += int(seed != winner)
                if n >= 2 and x == queries[-1] and (seed, winner) != (0, 1):
                    raise ValueError("lost hidden residual")
                if n == 33 and x == queries[0]:
                    res[3][0] = (values[0] >> 170) - 1
                    try:
                        check(values, res)
                    except ValueError:
                        pass
                    else:
                        raise ValueError("accepted corrupted upper bound")
            # Force rejection of nonfinite, finite outside range and values
            # just off the supported lattice, in both positions.
            for bad in [1, 0x277F, 0xA781, 0x7F80, 0x7FA1, 0xFFC0, 0x4301]:
                for weight in [False, True]:
                    path.write_bytes(
                        b"offset" + encode([bad if weight else 0] + [0] * (n - 1))
                    )
                    tiny = checkpoint.Tensor(path, 6, n * 2, (1, n))
                    data = frame(tiny, [encode([0 if weight else bad] + [0] * (n - 1))])
                    p = subprocess.run(
                        [BIN, path], input=data, capture_output=True, check=False
                    )
                    if p.returncode != 1 or p.stdout:
                        raise ValueError(f"accepted {bad:04x}")
                    rejections += 1
    if not flips:
        raise ValueError("no fallback correction tested")
    print(
        "full row certificates, tails, signed extremes, ties, corrections and rejection controls passed"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--base", type=Path, default=Path(".local/refs"))
    parser.add_argument("--states", type=Path)
    parser.add_argument(
        "--frame", type=Path, help="save the private query frame for other CPUs"
    )
    args = parser.parse_args()
    if args.states:
        replay(args.base, args.states, args.frame)
    elif args.frame:
        parser.error("--frame needs --states")
    else:
        synthetic()
