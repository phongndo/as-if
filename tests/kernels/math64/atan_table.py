"""Write the constants of kernels/math64/atan_core.h, or check them.

  python3 -B tests/kernels/math64/atan_table.py            compare with the header
  python3 -B tests/kernels/math64/atan_table.py --write    replace them

Everything is computed with integers in units of 2^-1700. A Lean theorem proves each constant again.
"""

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tests.kernels.math64.trig_table import BITS, ONE, PI, pair, show

HEADER = ROOT / "kernels/math64/atan_core.h"
STEPS = 128  # Table intervals between 0 and 1.


def arctan(t):
    """atan(t) for a fixed-point t <= 1, from the series for atan(t/8) after halving three times."""
    for _ in range(3):
        # tan(a/2) = t/(1 + sqrt(1 + t^2))
        root = isqrt((ONE << BITS) + t * t)
        t = t * ONE // (ONE + root)
    total, power, k = 0, t, 0
    while power:
        total += (-1) ** k * (power // (2 * k + 1))
        power = power * t // ONE * t // ONE
        k += 1
    return 8 * total


def isqrt(n):
    r = 1 << (n.bit_length() + 1) // 2
    while (s := (r + n // r) // 2) < r:
        r = s
    return r


def rows(values):
    return "\n".join("    {" + ", ".join(map(show, pair(v))) + "}," for v in values)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    assert abs(4 * arctan(ONE) - PI) < 1 << 40
    hi, lo = pair((ONE << BITS) // PI)
    parts = [
        (r"(ASIF_M64_ATAN\[129\]\[2\] = \{)\n.*?(\};)",
         "\n" + rows(arctan(j * ONE // STEPS) for j in range(STEPS + 1)) + "\n"),
        (r"(ASIF_M64_ATAN_TURN\[4\]\[2\] = \{)\n.*?(\};)",
         "\n" + rows([0, PI, PI // 2, PI // 2]) + "\n"),
        (r"(#define ASIF_M64_INV_PI_HI ).*?(\n)", show(hi)),
        (r"(#define ASIF_M64_INV_PI_LO ).*?(\n)", show(lo)),
    ]  # fmt: skip
    old = new = HEADER.read_text()
    for pattern, text in parts:
        new, n = re.subn(pattern, lambda m: m[1] + text + m[2], new, flags=re.DOTALL)  # noqa: B023
        if n != 1:
            sys.exit(f"{n} places for {pattern}")
    if args.write:
        HEADER.write_text(new)
    elif old != new:
        sys.exit("atan_core.h: a constant differs")


if __name__ == "__main__":
    main()
