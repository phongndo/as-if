"""Fixed-width controls and a fail-closed approval gate for head.cu."""

import hashlib
import math
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

WIDTH = 4096
ROWS = 132
DOCUMENTS = Path(__file__).parent
RECORDS = DOCUMENTS / "evidence" if (DOCUMENTS / "evidence").is_dir() else DOCUMENTS
CASES = RECORDS / "head-cases.txt"
REAL = RECORDS / "head-records.txt"


def fixture(folder):
    path, frame = folder / "matrix", folder / "fixture"

    def row(*words):
        return struct.pack(f"<{WIDTH}H", *(words * (WIDTH // len(words))))

    def prefix(a, b):
        return struct.pack("<HH", a, b) + bytes(2 * WIDTH - 4)

    # Binary32 rounding hides a strict lead. Row one has a
    # 2^-48 advantage over row zero under the first query. The final
    # tile contains another copy of row one.
    first = prefix(0x3F80, 0)
    better = prefix(0x3F80, 0x2B80)
    rows = [
        first,
        better,
        row(0xBF80),
        row(0x3F7F),
        row(0x3F80, 0xBF80),
        row(0x8000, 0),
        row(0xA780, 0x2780),
    ]
    for i in range(7, ROWS - 1):
        rows.append(
            row(
                0x3300 + i,
                0xB600 + i,
                0x3A88 + i,
                0xAB00 + i,
            )
        )
    rows.append(better)
    path.write_bytes(b"data" + b"".join(rows))
    queries = [
        prefix(0x3F80, 0x3B80),
        row(0x4300),
        row(0xC300),
        row(0x4300, 0xC300),
        row(0x2780, 0xA780),
        row(0x3781, 0xB301, 0x3001, 0x3981),
        row(0, 0x8000),
        prefix(0x8000, 0x2780),
    ]
    frame.write_bytes(
        struct.pack("<QIII", 4, ROWS, WIDTH, len(queries)) + b"".join(queries)
    )
    return path, frame, rows, queries


def commitments(path):
    records = []
    for line in path.read_text().splitlines():
        tag, name, winner, active, digest = line.split()
        if tag != "record" or len(digest) != 64:
            raise ValueError("bad record")
        records.append((name, int(winner), int(active), digest))
    return records


def compare(path, rows, expected, choices):
    if choices != [(i, a, b) for i, (_, a, b, _) in enumerate(expected)]:
        raise ValueError("choice or survivor count mismatch")
    with path.open("rb") as f:
        for name, _, _, digest in expected:
            data = f.read(48 * rows)
            if len(data) != 48 * rows or hashlib.sha256(data).hexdigest() != digest:
                raise ValueError("wrong lower, upper or exact scores for " + name)
        if f.read(1):
            raise ValueError("trailing output")


def execute(binary, path, frame, target, record, batches):
    expected = commitments(record)
    choices = []
    index = 0
    rows = struct.unpack_from("<I", frame.read_bytes(), 8)[0]
    with subprocess.Popen(
        [binary, path, frame, target],
        text=True,
        stdout=subprocess.PIPE,
        stdin=subprocess.PIPE,
    ) as child:
        if child.stdout is None or child.stdin is None:
            raise RuntimeError("missing pipes")
        try:
            for line in child.stdout:
                print(line, end="", flush=True)
                if line.startswith("choice "):
                    choices.append(tuple(map(int, line.split()[1:])))
                if line.startswith("ready "):
                    n = batches[index]
                    if n > len(expected) or line != f"ready {rows} {n}\n":
                        raise ValueError("unexpected batch")
                    compare(target, rows, expected[:n], choices)
                    print("approved", rows, n, flush=True)
                    choices.clear()
                    index += 1
                    child.stdin.write("ok\n")
                    child.stdin.flush()
        except BaseException:
            child.kill()
            raise
        if child.wait() or index != len(batches) or choices:
            raise ValueError("incomplete projection")


def controls(folder, binary, path, frame):
    for orig, offset, pattern in [
        (path, 4 + (ROWS - 1) * WIDTH * 2, 0x3F81),
        (frame, 20 + 2 * (WIDTH - 1), 0xA781),
        (frame, 20, 0x7F80),
    ]:
        bad = bytearray(orig.read_bytes())
        struct.pack_into("<H", bad, offset, pattern)
        dest = folder / "corrupt"
        dest.write_bytes(bad)
        p = subprocess.run(
            [
                binary,
                dest if orig == path else path,
                dest if orig == frame else frame,
                folder / "unused",
            ],
            input=b"ok\n",
            capture_output=True,
            check=False,
        )
        if (
            p.returncode != 1
            or b"ready " in p.stdout
            or b"projection failed" not in p.stderr
        ):
            raise ValueError("expected rejection before output")
    print("invalid input controls passed")


def lanes(folder, binary):
    # Small negative powers of two are represented exactly by the weight
    # codes. Make every maximum negative, a single exact zero, a unique
    # maximum on lane 31 and a tie that tests the butterfly order.
    path, frame = folder / "lanes", folder / "basis"
    columns: list[tuple[float, int, int, int]] = [
        (-1, -1, -int(i == 31), -int(i in (32, 64))) for i in range(ROWS - 1)
    ]
    columns.append((-0.5, 0, 0, 0))
    queries = (1, 2**-48, -1, -1)

    def encoded(row):
        return b"".join(struct.pack("<f", v)[2:] for v in row) + bytes(2 * (WIDTH - 4))

    path.write_bytes(b"".join(encoded(row) for row in columns))
    frame.write_bytes(
        struct.pack("<QIII", 0, ROWS, WIDTH, 4)
        + b"".join(
            encoded([x if k == j else 0 for k in range(4)])
            for j, x in enumerate(queries)
        )
    )
    stream = bytearray()
    records = []
    for j, (winner, count) in enumerate([(131, 1), (131, 1), (31, 1), (32, 2)]):
        data = bytearray()
        for sign in (-1, 1, 0):
            for row in columns:
                norm2 = sum(int(x * 2**48) ** 2 for x in row)
                norm = 1 + math.isqrt(norm2 - 1)
                # The 1 and -1 query entries lose one quantum 2^-15.
                # The smallest allowed positive value is exact.
                residual = 0 if j == 1 else 1 << 33
                exact = int(row[j] * queries[j] * 2**96)
                center = exact if j == 1 else (exact // 32768) * 32767
                value = center + sign * residual * norm if sign else exact
                data.extend(value.to_bytes(16, "little", signed=True))
        records.append(
            f"record lane{j} {winner} {count} {hashlib.sha256(data).hexdigest()}\n"
        )
        stream.extend(data)
    expected = folder / "lanes.txt"
    expected.write_text("".join(records))
    target = folder / "lanes.bin"
    execute(binary, path, frame, target, expected, [4])
    if target.read_bytes() != stream:
        raise ValueError("lane output mismatch")


def large_tie(folder, binary):
    # A stride-64 reduction places 65631 on the left before it meets
    # 65599 on the right. Both exceed UINT16_MAX. Both use bit 31 of
    # their warp ballot. All-zero ties alone miss left bias.
    path, frame = folder / "sparse", folder / "large"
    first, second, rows = 65599, 65631, 65636
    with path.open("wb") as f:
        f.truncate(rows * WIDTH * 2)
        for i in (first, second):
            f.seek(i * WIDTH * 2)
            f.write(struct.pack("<H", 0x3F80))
    frame.write_bytes(
        struct.pack("<QIIIH", 0, rows, WIDTH, 1, 0x3F80) + bytes(2 * WIDTH - 2)
    )
    # Both nonzero rows have a single exact product 1. Clipping both
    # positive codes gives 127/128 and 32767/32768. Here the residual
    # vectors are collinear, so the upper endpoint is the exact dot.
    result = bytearray(rows * 48)
    exact = 1 << 96
    lower = 2 * (127 * 32767 << 74) - exact
    for i in (first, second):
        for plane, value in enumerate((lower, exact, exact)):
            offset = (plane * rows + i) * 16
            result[offset : offset + 16] = value.to_bytes(16, "little")
    expected = folder / "large.txt"
    expected.write_text(
        f"record large {first} 2 {hashlib.sha256(result).hexdigest()}\n"
    )
    target = folder / "large.bin"
    execute(binary, path, frame, target, expected, [1])
    if target.read_bytes() != result:
        raise ValueError("large tie output mismatch")
    path.unlink()


def offline(folder, write):
    import checkpoint
    import readout
    import screen

    path, frame, rows, queries = fixture(folder)
    spec = checkpoint.Tensor(path, 4, ROWS * WIDTH * 2, (ROWS, WIDTH))
    encoded = []
    lines = []
    for j, (x, out) in enumerate(
        zip(queries, screen.infer(screen.CONTROL, spec, queries), strict=True)
    ):
        exact = readout.exact(spec, x, screen.ORACLE)
        _, winner, _ = screen.check(exact, out)
        data, live = screen.triplet(exact, out)
        if j == 0 and (
            winner != 1 or exact[1] - exact[0] != 1 << 218 or exact[-1] != exact[1]
        ):
            raise ValueError("lost sub-ULP winner")
        if j == 6 and (live != ROWS or winner != 0):
            raise ValueError("lost all-tie case")
        if j in (0, 5):
            picked = [0, 1, 2, 3, 4, 6, 11, 30, 131]
            sample = [struct.unpack("<4096H", rows[i]) for i in picked]
            screen.bounds(
                sample,
                struct.unpack("<4096H", x),
                (None, None, [out[2][i] for i in picked], [out[3][i] for i in picked]),
            )
        encoded.append(data)
        lines.append(
            f"record probe{j} {winner} {live} {hashlib.sha256(data).hexdigest()}\n"
        )
    if write:
        with CASES.open("x") as f:
            f.writelines(lines)
    if CASES.read_text() != "".join(lines):
        raise ValueError("changed reference")
    binary = Path("build/head-byte")
    target = folder / "dump"
    controls(folder, binary, path, frame)
    execute(binary, path, frame, target, CASES, [len(queries)])
    stream = b"".join(encoded)
    if target.read_bytes() != stream:
        raise ValueError("byte mismatch")
    expected = commitments(CASES)
    valid = [(i, a, b) for i, (_, a, b, _) in enumerate(expected)]
    for bad, choices in [
        (stream[:-16], valid),
        (stream + b"x", valid),
        (stream[16:] + stream[:16], valid),
        (stream, valid[::-1]),
    ]:
        target.write_bytes(bad)
        try:
            compare(target, ROWS, expected, choices)
        except ValueError:
            pass
        else:
            raise ValueError("approved corrupted projection")
    print("byte planes, nonwinning rows, ties and approval controls passed")
    lanes(folder, binary)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        offline(Path(tmp), sys.argv[1:] == ["--record"])
        if sys.argv[1:] == ["--high"]:
            large_tie(Path(tmp), Path("build/head-byte"))
