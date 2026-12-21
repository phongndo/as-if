"""Verify exact BF16 scores independently of FP32 projection and sampling."""

import struct
import subprocess
import sys
from fractions import Fraction

X = (0x3F80,) * 3
W = ((0x30C0, 0x30C0, 0x3D77), (0x3D77, 0x30C0, 0x3080))


def val(word):
    return Fraction(struct.unpack("<f", struct.pack("<I", word << 16))[0])


def check(binary):
    scores = [sum(val(x) * val(t) for x, t in zip(X, row, strict=True)) for row in W]
    excess = [(a - Fraction(247, 4096)) * (1 << 31) for a in scores]
    if excess != [6, 5]:
        raise ValueError(excess)
    print("exact excess in units 2^-31", *excess, flush=True)
    subprocess.run([binary], input=struct.pack("=9H", *X, *W[0], *W[1]), check=True)


if __name__ == "__main__":
    check(sys.argv[1])
