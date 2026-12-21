"""Exercise the comparison without either model. Never count it as a model replay."""

import hashlib
import struct
from pathlib import Path
from tempfile import TemporaryDirectory

from state import require
from test_state import rejects
from weights import compare, directory, outer, plan, region


def flip(data, offset, mask=1):
    return data[:offset] + bytes([data[offset] ^ mask]) + data[offset + 1 :]


def layouts():
    # Four distinct rows with all codes, including both signs of zero.
    # Write two independent patterns with columns [0..15] in block 0.
    codes, levels, packed = [], [], []
    for r in range(4):
        values = [(i + r + i // 16) % 16 for i in range(64)]
        codes.append(
            bytes(a + 16 * b for a, b in zip(values[::2], values[1::2], strict=True))
        )
        levels.append(bytes((r, 1, 126, 16 + r)))
        packed.append(
            levels[-1]
            + bytes(values[i] + 16 * values[i + 8] for i in range(64) if i % 16 < 8)
        )
    raw = b"".join(codes)
    level = b"".join(levels)
    for split, order in [(False, (0, 1, 2, 3)), (True, (0, 2, 1, 3))]:
        out = b"".join(packed[i] for i in order)
        compare(raw, level, out, 4, 64, split)
        rejects(compare, raw, level, out, 4, 64, not split)
        for i in (0, 3, 4, 35, 36, 143):
            for mask in (1, 128):
                rejects(compare, raw, level, flip(out, i, mask), 4, 64, split)
        rejects(compare, raw, level, out[:-1], 4, 64, split)
        rejects(compare, raw, level, out + b"0", 4, 64, split)
        # Matching invalid scales must still fail.
        rejects(compare, raw, flip(level, 2), flip(out, 2), 4, 64, split)

    data = struct.pack("<129f", *([21.0] * 128), 2688.0)
    packed = struct.pack("<128f", *([2.0**-7] * 128))
    outer(data, packed)
    rejects(outer, data, flip(packed, 508))
    rejects(outer, flip(data, 512), packed)


def headers():
    def name(s):
        return struct.pack("<Q", len(s)) + s

    def header(count=1, alignment=32, offset=32):
        index = struct.pack("<4sIQQ", b"GGUF", 3, count, 1)
        meta = name(b"general.alignment") + struct.pack("<II", 4, alignment)
        row = name(b"W") + struct.pack("<IQQIQ", 2, 64, 4, 40, offset)
        return index + meta + row * count

    data = header().ljust(128, b"\0")
    require(directory(data) == (128, {"W": ((64, 4), 40, 32)}), "GGUF fixture")
    rejects(directory, header(2).ljust(192, b"\0"))
    rejects(directory, header(alignment=3))
    rejects(directory, header(offset=16))
    for length in range(128):
        rejects(directory, data[:length])
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        path = root / "gg-test"
        item = ("gg", 0, 128, hashlib.sha256(data).hexdigest())
        path.write_bytes(data)
        require(region(root, False, path.name, item) == data, "slice")
        for bad in (flip(data, 127), data[:-1], data + b"0"):
            path.write_bytes(bad)
            rejects(region, root, False, path.name, item)
    plan()


if __name__ == "__main__":
    headers()
    layouts()
    print(
        "Inkling synthetic weight controls rejected corrupt headers, layouts, scales and slices"
    )
