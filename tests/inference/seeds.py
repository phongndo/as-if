"""Count differences over the *actual* Philox seeds on a frozen tree.

Both decoders get request ID 0 and the same seed at each step. After a
first disagreement no more model states are needed. The ID variant uses
the exact same token counts, permuted in token order, at each history.
"""

import argparse
import os
import struct
import subprocess
import tempfile
from pathlib import Path

import joint
import law
import test_joint

EXE = Path("build/smol-seeds")
TARGET = 1 << 32
WIDTH = 1 << 26
STEPS = 4


def transitions(tables):
    histories = sorted(tables, key=lambda h: (len(h), h))
    index = {h: i + 1 for i, h in enumerate(histories)}
    if index.get(()) != 1:
        raise ValueError("missing root")
    words = [len(tables)]
    for h in histories:
        pair = tables[h]
        for side in (0, 1):
            law_here = pair[side]
            words.append(len(law_here))
            for token, mass in law_here.items():
                child = 0
                if mass and pair[1 - side].get(token, 0):
                    child = (
                        len(tables) + 1
                        if token == test_joint.EOS or len(h) + 1 == STEPS
                        else index[(*h, token)]
                    )
                words.extend((token, mass, child))
    return struct.pack(f"<{len(words)}I", *words)


def count(data, start, stop, plain=False):
    raw = struct.pack("<II", start, stop - start) + data
    command = [str(EXE)] + (["--plain"] if plain else [])
    values = [int(i) for i in subprocess.check_output(command, input=raw).split()]
    validate(start, stop, values)
    return values


def validate(start, stop, values):
    if len(values) != 2 + 2 * STEPS or values[:2] != [start, stop]:
        raise ValueError("wrong partition or column count")
    for pos in (2, 2 + STEPS):
        chain = values[pos : pos + STEPS]
        if not 0 <= chain[0] <= chain[-1] <= stop - start or chain != sorted(chain):
            raise ValueError("invalid disagreement counts")


def direct(tables, start, stop):
    def failure(seed, ordered):
        h = ()
        for t in range(STEPS):
            draws = law.draw(0, t, seed)
            a, b = (
                law.sample(law.by_id(q) if ordered else q, draws) for q in tables[h]
            )
            if a != b:
                return t
            if a == test_joint.EOS:
                break
            h = (*h, a)
        return STEPS

    result = [start, stop]
    for flag in (False, True):
        failures = [failure(s, flag) for s in range(start, stop)]
        result.extend(sum(i <= t for i in failures) for t in range(STEPS))
    return result


def controls(data, tables):
    for lo, hi in [(0, 257), (6, 7), (WIDTH - 3, WIDTH + 128), (TARGET - 519, TARGET)]:
        ref = direct(tables, lo, hi)
        if count(data, lo, hi) != ref or count(data, lo, hi, True) != ref:
            raise ValueError(f"seed replay {lo}")
    for lo in range(0, TARGET, WIDTH):
        if count(data, lo, lo + 4096) != count(data, lo, lo + 4096, True):
            raise ValueError(f"bucket shortcut {lo}")
    print("seed controls passed")


def rows(raw):
    parts = raw.splitlines()
    if len(parts) != TARGET // WIDTH:
        raise ValueError("incomplete seed partition")
    result = []
    for start, line in zip(range(0, TARGET, WIDTH), parts, strict=True):
        record = list(map(int, line.split()))
        validate(start, start + WIDTH, record)
        result.append(record[2:])
    return [sum(c) for c in zip(*result, strict=True)]


def retained():
    raw = (joint.ROOT / "evidence/held-seeds.txt").read_bytes()
    identity = "16f68aa4fd30f7075558f420db91e600b6249cec6ca504a0985661458f57ed48"
    if joint.sha(raw) != identity:
        raise ValueError("changed seed counts")
    print("retained cumulative", *rows(raw))
    lines = raw.splitlines(keepends=True)
    for corrupted in (lines[:-1], [lines[0], *lines[:-1]], [*lines[1:], lines[0]]):
        try:
            rows(b"".join(corrupted))
        except ValueError:
            continue
        raise ValueError("accepted damaged partition")
    return raw


def sweep(folder, data, plain):
    # Exclusive append per completed partition. Do not mix executables
    # on a restart. A retained table also needs independent replication.
    folder.mkdir(exist_ok=True)
    mode = " plain" if plain else ""
    header = (
        joint.sha(data) + " " + joint.sha(EXE.read_bytes()) + mode + "\n"
    ).encode()
    meta = folder / "identity"
    if not meta.exists():
        if any(folder.iterdir()):
            raise ValueError("nonempty directory without identity")
        with meta.open("xb") as f:
            f.write(header)
    if meta.read_bytes() != header:
        raise ValueError("mixed sweep")
    result = []
    for lo in range(0, TARGET, WIDTH):
        path = folder / f"{lo:08x}.txt"
        if not path.exists():
            rec = count(data, lo, lo + WIDTH, plain)
            with tempfile.NamedTemporaryFile(dir=folder) as f:
                f.write((" ".join(map(str, rec)) + "\n").encode())
                f.flush()
                os.link(f.name, path)
        result.append(path.read_bytes())
        print(result[-1].decode().rstrip(), flush=True)
    text = b"".join(result)
    print("cumulative", *rows(text))
    dest = folder / "seeds.txt"
    if not dest.exists():
        with dest.open("xb") as f:
            f.write(text)
    if dest.read_bytes() != text:
        raise ValueError("different final table")
    print("sha256", joint.sha(text))
    return text


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--sweep", type=Path)
    p.add_argument("--plain", action="store_true", help="bypass all lookup shortcuts")
    args = p.parse_args()
    doc = test_joint.fixture()
    joint.traverse(doc)
    tables = joint.indexed(doc)
    data = transitions(tables)
    controls(data, tables)
    reference = retained()
    if args.sweep and sweep(args.sweep, data, args.plain) != reference:
        raise ValueError("failed to replicate retained counts")


if __name__ == "__main__":
    main()
