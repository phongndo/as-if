"""Require the raw comparator to detect even class-preserving mutations."""

import subprocess
import sys


def check(name, lo, hi, status, message=""):
    cmd = [sys.argv[1], name, f"{lo:x}", f"{hi:x}"]
    p = subprocess.run(cmd, check=False, capture_output=True)
    text = message.encode()
    if (p.returncode, p.stdout, p.stderr) != (
        status,
        b"" if status else text,
        text if status else b"",
    ):
        raise ValueError((cmd, p, message))


for word, expected in (
    (0x80000000, 0),
    (0x3F800000, 0x3F800001),
    (0x7FC00001, 0x7FC00000),
    (0x7F800001, 0x7FC00001),
    (0xFFFFFFFF, 0xFFFFFFFE),
):
    name = "sechf" if word == 0xFFFFFFFF else "exp2f"
    check(
        name,
        word - 3,
        word + 1,
        1,
        f"{name} {word:08x} historical={word:08x} current={expected:08x}\n",
    )
    check(
        "log2f",
        word - 3,
        word + 1,
        0,
        f"log2f [{word - 3:x},{word + 1:x}) equal=4 sum={4 * word - 6:016x}\n",
    )

check("exp2f", 0x40000000, 0x40000001, 2)
check("unknown", 0, 1, 2)
check("exp2f", 1, 1, 2)
check("exp2f", 0, (1 << 32) + 1, 2)
print(
    "Raw comparator rejected signed zero, ULP, NaN, last word and environment changes"
)
