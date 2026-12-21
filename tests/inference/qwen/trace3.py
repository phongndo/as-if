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


if __name__ == "__main__":
    for index in range(3):
        trial(sys.argv[1], index)
