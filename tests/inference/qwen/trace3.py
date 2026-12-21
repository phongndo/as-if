"""Every target can be the unique exact winner of the same rounded record."""

import struct
import subprocess
import sys
from fractions import Fraction

import screen

QUERY = [0x3F90, 0x3F80, 0x3F80]
SMALL = [0x3F68, 0x3280, 0x3280]
LARGE = [0x3F68, 0x3380, 0x3380]
FIRST = [0x3F68, 0x33C0, 0x3200]
TIED = "3f828000 3f828000 3f828000 3f82"
AHEAD = "3f828000 3f828001 3f828001 3f83"


def trial(binary, target):
    rows = [FIRST] + [LARGE if i == target else SMALL for i in (1, 2)]
    exact = [
        Fraction(screen.direct(row, list(map(screen.integer, QUERY))), 1 << 266)
        for row in rows
    ]
    if exact.index(max(exact)) != target or exact.count(max(exact)) != 1:
        raise ValueError("wrong exact winner")
    payload = b"".join(struct.pack("=3H", *row) for row in [QUERY, *rows])
    output = subprocess.check_output([binary], input=payload).decode().splitlines()
    if output != [AHEAD, TIED, TIED]:
        raise ValueError(f"unexpected trace {output}")
    print(
        "winner",
        target,
        "excess",
        [(s - Fraction(261, 256)) * (1 << 27) for s in exact],
    )


def as_fraction(word):
    return Fraction(struct.unpack("<f", struct.pack("<I", word << 16))[0])


def access(binary):
    """Exercise each distinct transition used in the adaptive lower bound."""
    x = [0x3F90, 0x3F80, 0x3F8A, 0x3F80]
    leader = [0x3F68, 0x3383, 0x3080, 0x3300]
    challenger = [0x3F68, 0x3300, 0x3300, 0x3300]
    base = [leader, challenger]

    def exact(w):
        return sum(as_fraction(v) * as_fraction(t) for v, t in zip(x, w, strict=True))

    gap = exact(leader) - exact(challenger)
    if gap != Fraction(10, 1 << 37):
        raise ValueError("wrong access margin")
    count = 0
    for i, row in enumerate(base):
        for j, bit in enumerate((0, 7, 8), start=1):
            for b in (bit,) if i == 0 else range(7):
                modified = row.copy()
                modified[j] ^= 1 << b
                delta = exact(modified) - exact(row)
                if not (delta < -gap if i == 0 else delta > gap):
                    raise ValueError("no reversal")
                # Both rows reach their absorbing binary32 states after
                # two terms. Test any later column from the same state.
                last = max(2, j)
                payload = b"".join(
                    struct.pack("=3H", w[0], w[1], w[last])
                    for w in (x, *base, modified)
                )
                records = subprocess.check_output([binary], input=payload)
                if records.decode().splitlines() != [AHEAD, TIED, (AHEAD, TIED)[i]]:
                    raise ValueError(f"visible change at {i} {j} {b}")
                count += 1
    print(f"{count} single-bit reversals, no visible accumulator change, gap={gap}")


if __name__ == "__main__":
    for index in range(3):
        trial(sys.argv[1], index)
    access(sys.argv[1])
