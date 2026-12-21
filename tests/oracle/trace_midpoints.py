"""Check binary32 decisions in the presence of an exact binary64 midpoint."""

import argparse
import math
import re
import struct
import subprocess
from fractions import Fraction
from pathlib import Path

TIES = (
    ("exp2m1f", 54, Fraction(2) ** 54 - 1),
    ("exp2m1f", -54, Fraction(2) ** -54 - 1),
    ("exp2f", -1075, Fraction(2) ** -1075),
    ("exp10f", 23, Fraction(10) ** 23),
    ("exp10m1f", 16, Fraction(10) ** 16 - 1),
)
GRAPHS = (
    ("softplusf", "39ea41d0", "3f3180bd", "3f3180bc"),
    ("logsigmoidf", "b9ea41d0", "bf3180bd", "bf3180bc"),
    ("mishf", "b3a00000", "b33fffff", "b33fffff"),
    ("normcdff", "33a06c99", "3f000001", "3f000000"),
    ("normcdff", "b3206c99", "3effffff", "3f000000"),
)
PASS = "checked=1 wrong=0 unresolved=0 refined=0 signaling_outputs=0\n"


def word(x):
    return struct.pack(">f", x).hex()


def tie(z):
    # Verify the exact halfway relation and which neighbor has even LSB.
    even = float(z)
    odd = math.nextafter(even, math.inf if even < z else -math.inf)
    if (
        Fraction(even) + Fraction(odd) != 2 * z
        or struct.pack(">d", even)[-1] & 1
        or not struct.pack(">d", odd)[-1] & 1
        or word(even) != word(odd)
    ):
        raise ValueError("expected a binary64 midpoint inside one binary32 cell")
    return even


def dyadic32(z):
    """Direct nearest-even magnitude, including overflow, with integer division."""
    m, d = abs(z.numerator), z.denominator
    if d & (d - 1):
        raise ValueError("non-dyadic test value")
    if m == 0:
        return "00000000"
    power = max(-149, m.bit_length() - d.bit_length() - 23)
    scale = d << max(power, 0)
    q, r = divmod(m << max(-power, 0), scale)
    q += 2 * r > scale or (2 * r == scale and q & 1)
    w = min(0x7F800000, q + ((power + 149) << 23))
    return f"{w | ((z < 0) << 31):08x}"


def integers(exe):
    for exact, expected_word in (
        (Fraction(0), "00000000"),
        (Fraction(2) ** -150, "00000000"),
        (-(Fraction(2) ** -150), "80000000"),
        (Fraction(2) ** 25 - 1, "4c000000"),
        (Fraction(2) ** -25 - 1, "bf800000"),
        (Fraction(2) ** 128 - 2**103, "7f800000"),
    ):
        if dyadic32(exact) != expected_word:
            raise ValueError(f"failed exact division control {exact}")
    inputs = []
    expected = []
    for name, base, lo, hi, offset in (
        ("exp2f", 2, -1075, 1075, 0),
        ("exp2m1f", 2, -96, 96, 1),
        ("exp10f", 10, 0, 28, 0),
        ("exp10m1f", 10, 0, 28, 1),
    ):
        for x in range(lo, hi + 1):
            inputs.append(f"{name} {word(x)}")
            expected.append(dyadic32(Fraction(base) ** x - offset))
    result = subprocess.run(
        [exe, "--vectors"],
        input="\n".join(inputs) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    lines = [f"{a} {b}" for a, b in zip(inputs, expected, strict=True)]
    lines.append(f"end {len(inputs)}")
    if result.stderr or result.stdout != "\n".join(lines) + "\n":
        raise ValueError("incorrect or incomplete integer-power reference")
    print(f"Oracle trace checked {len(inputs)} integer powers by exact division")


def invoke(exe, name, arg, code=0, dump=False):
    command = [exe, "--dump"] if dump else [exe, name, arg]
    result = subprocess.run(
        command,
        input=f"{name} {arg}\n" if dump else "",
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode != code or result.stderr:
        raise ValueError((command, result.returncode, result.stderr, result.stdout))
    return result.stdout


def trace(exe, name, arg, direct, via, even=None):
    out = invoke(exe, name, arg)
    tail = f"{name} {arg} got={direct} want={direct} precision=96 match\n" + PASS
    match = re.fullmatch(
        r"enclosure=\[[^ \n]+\] rn64=([^ \n]+) via64=([0-9a-f]{8}) (.+)",
        out,
        re.DOTALL,
    )
    if not match or match[2] != via or match[3] != tail:
        raise ValueError(out)
    value = float.fromhex(match[1])
    if word(value) != via or (
        even is not None and struct.pack(">d", even) != struct.pack(">d", value)
    ):
        raise ValueError(out)


def check(exe, gap, wide):
    for name, x, z in TIES:
        even = tie(z)
        arg, direct = word(x), word(even)
        only = f"{name} {arg} got={direct} want={direct} precision=96 match\n" + PASS
        if invoke(exe, name, arg, dump=True) != only:
            raise ValueError(f"range reference failed {name} {arg}")
        if gap:
            out = invoke(exe, name, arg, code=1)
            if out != (
                f"{name} {arg} got={direct} want=00000000 precision=3072 unresolved\n"
                "checked=1 wrong=0 unresolved=1 refined=1 signaling_outputs=0\n"
            ):
                raise ValueError(out)
        elif wide:
            out = invoke(exe, name, arg)
            if out != (
                f"rn64=unresolved via64={direct} "
                f"{name} {arg} got={direct} want={direct} precision=3072 match\n"
                "checked=1 wrong=0 unresolved=0 refined=1 signaling_outputs=0\n"
            ):
                raise ValueError(out)
        else:
            trace(exe, name, arg, direct, direct, even)
    for row in GRAPHS:
        trace(exe, *row)
    if gap:
        print("Reproduced five single-word diagnostic failures")
    elif wide:
        print(
            "Oracle trace preserved five FP32 verdicts across unresolved binary64 ties"
        )
    else:
        integers(exe)
        print(
            "Oracle trace resolved five binary64 midpoints and five activation controls"
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--expect-gap", action="store_true")
    modes.add_argument("--wide", action="store_true")
    args = parser.parse_args()
    check(args.executable.resolve(), args.expect_gap, args.wide)
