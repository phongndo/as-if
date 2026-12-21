"""Portable corruption controls. No private cache or accelerator required."""

import struct

from controls import coordinate, edit, location, successor
from state import VISITS, layout, mix, require, splice


def fixture(n, change):
    """Generate the expected format, with independent type descriptors and slot markers."""
    chunks = [struct.pack("<II", 0xAF143CD8, 0)]
    for slots in (list(range(5, 48, 6)), [i for i in range(48) if i % 6 < 5]):
        chunks.append(struct.pack("<II", 1, n))
        chunks.extend(struct.pack("<iII", j, 1, 0) for j in range(n))
        chunks.append(struct.pack("<IIII", 1, len(slots), 0, 0))
        for is_v in (False, True):
            for i in slots:
                marker = bytes([i, change])
                if is_v:
                    chunks.append(struct.pack("<III", 1, 2, 1024))
                    chunks.append(marker * (1024 * n))
                else:
                    chunks.append(struct.pack("<IQ", 1, 2048))
                    chunks.append(marker[::-1] * (1024 * n))
    chunks.append(struct.pack("<IiIII", 1, n - 1, 0, 0, 48))
    for i in range(48):
        chunks.extend([struct.pack("<IQ", 0, 79872), bytes((i, change)) * 39936])
    chunks.append(bytes(48 * 12))
    return b"".join(chunks)


def rejects(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise RuntimeError(f"invalid {f.__name__} input accepted")


def main():
    require(set(VISITS) == set(range(48)) and len(VISITS) == 48, "visit order")
    for n in (1, 16, 17, 18, 64):
        data = fixture(n, 1)
        layout(data, n)
        require(len(data) == 3836236 + 196632 * n, "packed length")
    a, b = (fixture(16, i) for i in [1, 2])
    spans = layout(a, 16)
    require(len(a) == 6982348, "pinned prefix")
    for slot, lane, pos, offset in [(10, 609, 4, 2150648), (13, 1000, 8, 2228728)]:
        require(coordinate(a, offset) == (slot, lane, pos), "V transpose")
        require(location(a, edit(a, offset)) == offset, "rank step")
        rejects(location, a, edit(edit(a, offset), offset))
    for k in range(8):
        m = mix(a, b, k)
        for (kind, i), span in spans.items():
            src = b if k & {"K": 1, "V": 2, "R": 4}[kind] else a
            require(m[span] == src[span], (kind, i, k))
    for i in (
        0,
        4,
        8,
        12,
        16,
        20,
        24,
        *(s.start - 4 for s in spans.values()),
        len(a) - 1,
    ):
        damaged = bytearray(a)
        damaged[i] ^= 1
        rejects(layout, damaged, 16)
    rejects(layout, a[:-1], 16)
    rejects(layout, a + bytes(1), 16)
    rejects(layout, a, 17)
    rejects(coordinate, a, spans["K", 0].start)
    rejects(location, a, a)
    rejects(splice, a, a, 16, [("V", 48)])
    rejects(mix, a, a, 8)
    # Check both signs and zero at the seam against struct's half decoder.
    for v in range(65536):
        if v & 32767 >= 0x7C00 or v == 0x7BFF:
            rejects(successor, v)
            continue
        x, y = struct.unpack("<ee", struct.pack("<HH", v, successor(v)))
        require(x < y or (v == 0x8000 and successor(v) == 0), "rank direction")
    print("Inkling state schema, transplant masks and malformed input controls passed")


if __name__ == "__main__":
    main()
