"""Write the constants of kernels/math64/trig_core.h, trig_turn.h and trig_reduce.h, or check
them.

  python3 -B tests/kernels/math64/trig_table.py            compare with the headers
  python3 -B tests/kernels/math64/trig_table.py --write    replace them

Everything is computed with integers in units of 2^-1700. A Lean theorem proves each constant again.
"""

import argparse
import re
import sys
from fractions import Fraction
from pathlib import Path

HEADERS = Path(__file__).resolve().parents[3] / "kernels/math64"
BITS = 1700
ONE = 1 << BITS
STEPS = 256  # Table intervals in a quarter turn.
LIMBS = 19  # Limbs of 2/pi, after two zero limbs.


def arctan(q):
    """atan(1/q)."""
    total, power, k = 0, ONE // q, 0
    while power:
        total += (-1) ** k * (power // (2 * k + 1))
        power //= q * q
        k += 1
    return total


PI = 16 * arctan(5) - 4 * arctan(239)


def sine(t):
    """sin(t) for a fixed-point t."""
    total, term, k = 0, t, 1
    while term:
        total += term
        term = -(term * t // ONE * t // ONE) // ((k + 1) * (k + 2))
        k += 2
        if abs(term) <= 1:
            break
    return total


def pair(v):
    """The nearest double, and the nearest double to the rest."""
    v = Fraction(v, ONE)
    hi = Fraction(float(v))
    return hi, Fraction(float(v - hi))


def show(q):
    x = float(q)
    assert Fraction(x) == q
    return re.sub(r"\.?0*p", "p", x.hex()) if q else "0.0"


def table():
    rows = []
    for j in range(STEPS + 1):
        # The ends are exact.
        v = 0 if j == 0 else ONE if j == STEPS else sine(PI * j // (2 * STEPS))
        rows.append("    {" + ", ".join(map(show, pair(v))) + "},")
    return "\n".join(rows)


def limbs():
    top = 64 * LIMBS
    n = (2 << (BITS + top)) // PI
    words = [
        0,
        0,
        *(n >> (64 * (LIMBS - 1 - i)) & 0xFFFFFFFFFFFFFFFF for i in range(LIMBS)),
    ]
    words = [f"0x{w:016x}" for w in words]
    return "\n".join(
        "    " + ", ".join(words[i : i + 4]) + "," for i in range(0, len(words), 4)
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    hi, lo = pair(PI)
    half_hi, half_lo = pair(PI // 2)
    want = {
        "trig_core.h": [
            (r"(ASIF_M64_SINE\[257\]\[2\] = \{)\n.*?(\};)", "\n" + table() + "\n"),
        ],
        "trig_turn.h": [
            (r"(#define ASIF_M64_PI_HI ).*?(\n)", show(hi)),
            (r"(#define ASIF_M64_PI_LO ).*?(\n)", show(lo)),
        ],
        "trig_reduce.h": [
            (r"(ASIF_M64_TWO_OVER_PI\[21\] = \{)\n.*?(\};)", "\n" + limbs() + "\n"),
            (r"(#define ASIF_M64_HALF_PI_HI ).*?(\n)", show(half_hi)),
            (r"(#define ASIF_M64_HALF_PI_LO ).*?(\n)", show(half_lo)),
        ],
    }
    bad = 0
    for name, parts in want.items():
        path = HEADERS / name
        if not path.is_file():
            continue
        old = new = path.read_text()
        for pattern, text in parts:
            new, n = re.subn(
                pattern, lambda m, text=text: m[1] + text + m[2], new, flags=re.DOTALL
            )
            if n != 1:
                sys.exit(f"{name}: {n} places for {pattern}")
        if args.write:
            path.write_text(new)
        elif old != new:
            print(f"{name}: a constant differs")
            bad = 1
    sys.exit(bad)


if __name__ == "__main__":
    main()
