"""Inspect one narrowly pinned llama.cpp sequence-state layout.

Text-only Inkling 2 Mini, llama.cpp 1579b02, sequence 0, one stream,
non-flash attention, F16 K/V, F32 recurrent state, prefix at positions
0..n-1. This is a checked intervention protocol for these model runs.
Never feed untrusted input to the native model loader or state reader.
"""

import argparse
import hashlib
import struct
from pathlib import Path

# Slot order follows allocation in models/inkling2-loop.cpp. The tail
# executes after the second and third passes through the core.
VISITS = (*range(18), *range(24, 48), *range(18, 24))
GROUPS = "KVR"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def layout(data, n):
    """Return the exact byte ranges indexed by kind and physical cache slot."""
    require(1 <= n <= 64, "prefix length")
    cursor = 0
    parts = {}

    def fields(*expected):
        nonlocal cursor
        encoded = struct.pack("<" + "I" * len(expected), *expected)
        if data[cursor : cursor + len(encoded)] != encoded:
            raise ValueError(
                f"unexpected state header at byte {cursor}, expected {expected}"
            )
        cursor += len(encoded)

    def part(kind, slot, length):
        nonlocal cursor
        key = (kind, slot)
        require(
            key not in parts and cursor + length <= len(data), (key, cursor, length)
        )
        parts[key] = slice(cursor, cursor + length)
        cursor += length

    fields(0xAF143CD8, 0)
    # Full attention first, then the sliding window. Up to length 64
    # both caches retain the entire prefix.
    for full in (True, False):
        slots = [slot for slot in range(48) if (slot % 6 == 5) == full]
        fields(1, n)
        for pos in range(n):
            fields(pos, 1, 0)
        fields(1, len(slots), 0, 0)
        for kind in "KV":
            for slot in slots:
                # K is position-major. V is transposed. This test
                # exchanges complete payloads and preserves the strides.
                if kind == "K":
                    fields(1, 2048, 0)
                else:
                    fields(1, 2, 1024)
                part(kind, slot, n * 2048)

    fields(1, n - 1, 0, 0, 48)
    for slot in range(48):
        fields(0, 79872, 0)
        part("R", slot, 79872)
    fields(*([0] * 144))  # empty S records with 12-byte descriptors
    require(
        len(parts) == 144 and cursor == len(data), ("state length", cursor, len(data))
    )
    return parts


def splice(cpu, metal, n, keys):
    """Replace only specified payloads. Both sources must have the same layout."""
    a = layout(cpu, n)
    b = layout(metal, n)
    require(a == b, "incompatible layouts")
    keys = tuple(keys)
    require(
        set(keys) <= a.keys() and len(set(keys)) == len(keys),
        "unknown or repeated slot",
    )
    data = bytearray(cpu)
    for key in keys:
        data[a[key]] = metal[b[key]]
    return bytes(data)


def mix(cpu, metal, mask):
    require(0 <= mask < 8, "bad mask")
    return splice(
        cpu,
        metal,
        16,
        [
            (kind, slot)
            for i, kind in enumerate(GROUPS)
            if mask & (1 << i)
            for slot in VISITS
        ],
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cpu", type=Path)
    p.add_argument("metal", type=Path)
    p.add_argument("destination", type=Path)
    args = p.parse_args()
    a, b = args.cpu.read_bytes(), args.metal.read_bytes()
    require(mix(a, b, 0) == a and mix(a, b, 7) == b, "unaccounted bytes")
    args.destination.mkdir()
    seen = set()
    for mask in range(8):
        data = mix(a, b, mask)
        digest = hashlib.sha256(data).hexdigest()
        require(digest not in seen, "ineffective intervention")
        seen.add(digest)
        path = args.destination / f"mix{mask}.state"
        path.write_bytes(data)
        print(digest, "", path)


if __name__ == "__main__":
    main()
