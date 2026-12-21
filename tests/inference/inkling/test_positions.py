"""Place the FMA tie at each of the eight x86 lanes independently.

One active four-code group per Q8_0 block. The sixteen distinct rows
ask for a particular lane and sign. Exactly two rows intersect the
active group. The positive and negative residuals disappear together
if the second product is rounded separately.
"""

import argparse
import hashlib
import itertools
import math
import struct
from pathlib import Path

from ggml_probe import Library
from q8_ref import encode, reference
from state import require
from test_fusion import LIBS
from test_q8 import driver


def make(k, j, lane, swap, left, right):
    # Both products have a common factor 2**(k+j-34).
    # 12*87*11*1461 = 16778124, (101+12*127)*7*1475 = 16778125.
    scale = (11 + 8 * j, (14 + 8 * j) if k else 7)
    halves = (1461 + 1024 * k, 1475 + 1024 * max(0, k - 1))
    x = bytearray()
    values = []
    for side in (int(swap), int(not swap)):
        codes = bytearray(32)
        codes[4 * lane + left] = (87, 101)[side]
        codes[4 * lane + right] = 127
        x.extend(struct.pack("<H", halves[side]) + codes)
        d = struct.unpack("<e", struct.pack("<H", halves[side]))[0]
        values.extend(u * d for u in codes)
    weights = bytearray()
    answer = []
    for neg, row in itertools.product((0, 8), range(8)):
        block = bytearray(36)
        for side in (0, 1):
            group = 2 * (side ^ swap) + row // 4
            block[group] = scale[side]
            for position, nibble in ((left, (15, 1)[side]), (right, (0, 7)[side])):
                offset = 4 * (row % 4) + position
                block[4 + 8 * group + offset % 8] |= (nibble ^ neg) << (
                    4 * (offset // 8)
                )
        weights += block
        active = row == lane and not swap
        answer.append(math.ldexp(-1 if neg else 1, k + j - 34) if active else 0.0)
    return (
        struct.pack("<64f", *values),
        bytes(weights),
        bytes(x),
        bytes(64) + struct.pack("<16f", *answer),
    )


def cases():
    for k, j in ((0, 0), (7, 6), (29, 14)):
        for lane, swap in itertools.product(range(8), (False, True)):
            for left, right in itertools.permutations(range(4), 2):
                case = k, j, lane, swap, left, right
                yield case, *make(*case)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("portable", "vnni", "direct", "amd", "apple"))
    p.add_argument("exe", type=Path)
    args = p.parse_args()
    lib = None
    if args.mode in LIBS:
        name, expected = LIBS[args.mode]
        require(
            args.exe.name == name
            and hashlib.sha256(args.exe.read_bytes()).hexdigest() == expected,
            "library identity",
        )
        lib = Library(args.exe)
    check = hashlib.sha256()
    total = 0
    for case, src, w, x, answer in cases():
        require(encode(src, True) == x == encode(src, False), ("quantization", case))
        require(reference(w, x) == answer, ("reference", case))
        if lib is not None:
            require(lib.convert(src) == x, ("physical encoder", case))
            actual = lib.project(w, x)
            require(
                actual == (answer[:64] if args.mode == "apple" else answer[64:]),
                ("physical dot", case),
            )
        else:
            driver(args.exe, w, x, answer, case, direct=args.mode == "direct")
        check.update(src + w + x + answer)
        total += 1
    require(
        total == 576
        and check.hexdigest()
        == "a42acaaf9e35d3c5dc53bf727703bd1ebc499a3e9cfe407a6784a3621d1a80fd",
        ("coverage", total, check.hexdigest()),
    )
    print("NV Q8 positions", args.mode, total, check.hexdigest())


if __name__ == "__main__":
    main()
