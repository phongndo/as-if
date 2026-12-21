"""Offline oracle mutation tests. No model files or tensor packages needed."""

import contextlib
import io
import math
import random
import struct
import subprocess
import tempfile
from pathlib import Path

import checkpoint
import dot16
import readout


def integer(i, bf=True):
    # Use struct's binary16 or widened BF16 via its binary32 implementation.
    if bf:
        v = struct.unpack("<f", struct.pack("<I", i << 16))[0]
    else:
        v = struct.unpack("<e", struct.pack("<H", i))[0]
    return int(math.ldexp(v, 133 if bf else 24))


def encoding(bf):
    f, b = (7, 127) if bf else (10, 15)
    inf = (2 * b + 1) << f
    # Every finite encoding and quarter, half and three-quarter positions of
    # every finite successor interval. The last interval ends at a carry.
    for i in range(inf):
        a = integer(i, bf)
        c = integer(i + 1, bf) if i + 1 < inf else 2 * a - integer(i - 1, bf)
        for sign in (0, 32768):
            x = integer(sign + i, bf)
            if dot16.decode(sign + i, f, b) != x:
                raise ValueError(f"decode {bf} {sign + i:04x}")
            for offset in range(4):
                z = a * (4 - offset) + c * offset
                expected = sign + i + int(offset > 2 or offset == 2 and i % 2 == 1)
                actual = dot16.rounded(-z if sign else z, 1 - b - f - 2, f, b)
                if actual != (expected if z else 0):
                    raise ValueError(f"round {bf} {sign + i:04x} {offset}")


def matrix(binary):
    rng = random.Random(194)

    def sample():
        return rng.randrange(0x7F80) + 32768 * rng.randrange(2)

    def pack(values):
        return struct.pack("<4096H", *values)

    rows = [[k] * 4096 for k in [1, 0x7F7F, 0xFF7F, 0x3F80, 0xBF80]]
    rows.extend([[sample() for _ in range(4096)] for _ in range(12)])
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "probes"
        # One negative underflow and eleven positive zeros all tie at
        # the output precision. Before rounding, row zero loses.
        path.write_bytes(struct.pack("<12H", 0x8001, *([0] * 11)))
        tiny = checkpoint.Tensor(path, 0, 24, (12, 1))
        report = io.StringIO()
        with contextlib.redirect_stdout(report):
            sums = readout.compare(tiny, b"\x01\x00", b"\x00\x80" + bytes(22), binary)
        if sums != [-1] + [0] * 11 or (
            f"RN16 winners {list(range(12))}\n" not in report.getvalue()
        ):
            raise ValueError("incomplete signed-zero ties")
        path.write_bytes(b"offset" + b"".join(map(pack, rows)))
        spec = checkpoint.Tensor(path, 6, len(rows) * 8192, (len(rows), 4096))
        for x in [*rows[:3], rows[-1]]:
            expected = [
                sum(integer(a) * integer(b) for a, b in zip(x, y, strict=True))
                for y in rows
            ]
            if expected != readout.exact(spec, pack(x), binary):
                raise ValueError("BF16 row arithmetic")
        for bad in [b"", bytes(8191), pack([0x7FC0] * 4096), bytes(8193)]:
            raw = struct.pack("<QII", 6, len(rows), 4096) + bad
            r = subprocess.run(
                [binary, path], input=raw, capture_output=True, check=False
            )
            if r.returncode != 1 or r.stdout:
                raise ValueError("accepted malformed frame")
        path.write_bytes(path.read_bytes()[:-1])
        try:
            readout.exact(spec, pack(x), binary)
        except subprocess.CalledProcessError:
            return
        raise ValueError("accepted truncated weight row")


if __name__ == "__main__":
    for mode in (True, False):
        encoding(mode)
    matrix("build/bf16-readout")
    if readout.rounding(10435428085 << (266 - 31)) != (0x409B, 0x409C):
        raise ValueError("lost BF16 midpoint")
    print("binary16 and BF16 encodings, BF16 readout and malformed frames passed")
