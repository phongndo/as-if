"""Invert the two rounding boundaries in exact units of 2^-149."""

import argparse
import hashlib
import struct
import subprocess
from pathlib import Path

STEP = 1 << 97  # Binary64 spacing at one
MID = (1 << 28) * STEP
MAX = 1 << 29


def cap(m):
    """Largest permitted binary32 word, rounding each cut down *once*."""
    if m == 0:
        return 0x7F7FFFFF
    # Largest rounded step that fits, then take its upper midpoint.
    # The endpoint belongs to this step precisely if it is even.
    allowed = (1 << 28) // m
    first = allowed * STEP + STEP // 2 - (allowed & 1)
    last = (MID + STEP // 2) // m
    value = min(first, last)
    shift = max(0, value.bit_length() - 24)
    return (value >> shift) + (shift << 23)


def endpoints(m, w):
    e, f = divmod(w, 1 << 23)
    value = f if not e else ((1 << 23) + f) << (e - 1)
    q, r = divmod(value, STEP)
    step = q + (r * 2 > STEP or (r * 2 == STEP and q % 2))
    return m * step * STEP <= MID, m * value <= MID + STEP // 2


def cases(full):
    counts = [
        *range(1, 1 << 16),
        *(
            2**e + i
            for e in range(16, 30)
            for i in (-1, 0, 1)
            if (1 << 16) <= 2**e + i <= MAX
        ),
    ]
    for m in counts:
        mode = 2 if m <= 256 else int(m <= 1024 or (full and m < 65536))
        boundary = cap(m)
        for w in range(boundary - 1, boundary + 2):
            yield m, w, mode
    # Including the two analytical equality cases and each side of
    # the two order controls with actual exponential results.
    for m, w in (
        (177, 3033169),
        (1 << 27, 3),
    ):
        v = int.from_bytes(struct.pack("<f", w * 2**-53), "little")
        yield m, v, int(full)
        yield m + 1, v, int(full)
    for m, w in (
        (33, 0x30F83E0F),
        (34, 0x30F0F0F1),
        (70, 0x306A0EA2),
        (81, 0x304A4586),
    ):
        yield m, w, 2
    for m in (0, 1, 2, 255, MAX, MAX + 1, 0xFFFFFFFF):
        for w in (
            0,
            1,
            0x7FFFFF,
            0x800000,
            0x33800000,
            0x3F800000,
            0x7F7FFFFF,
            0x7F800000,
            0x7FC00001,
            0x80000000,
            0xFFFFFFFF,
        ):
            yield m, w, 0


def check(rows, actual):
    failures = [0, 0]
    for (m, w, mode), code in zip(rows, actual, strict=True):
        valid = m <= MAX and w < 0x7F800000
        expected = int(valid and w <= cap(m))
        if valid:
            first, last = endpoints(m, w)
            if expected != (first and last):
                raise ValueError(("boundary inversion", m, w))
            if mode:
                failures[0] += first and not last
                failures[1] += last and not first
                expected |= 8 | first << 1 | last << 2
                if mode == 2:
                    # The interior may all succeed despite an endpoint
                    # failure. Check all placements whenever guaranteed.
                    expected |= 16 if first and last else code & 16
        if code != expected:
            raise ValueError((m, hex(w), mode, code, expected))
    if not all(failures):
        raise ValueError("no witnesses for dropping either bound")
    return failures


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary", type=Path)
    p.add_argument(
        "--full", action="store_true", help="both orders at every width through 65536"
    )
    args = p.parse_args()
    rows = list(cases(args.full))
    data = struct.pack("=I", len(rows)) + b"".join(
        struct.pack("=3I", *row) for row in rows
    )
    proc = subprocess.run([args.binary], input=data, capture_output=True, check=True)
    if proc.stderr:
        raise ValueError(proc.stderr[:256])
    failures = check(rows, proc.stdout)
    print("dropping the mass and step limits gave false accepts", *failures)
    print(
        f"OnePlus boundaries checked {len(rows)} records sha256={hashlib.sha256(data).hexdigest()}"
    )


if __name__ == "__main__":
    main()
