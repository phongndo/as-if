"""Write the constants of kernels/math64/log_core.h and log2.h, or check them.

  python3 -B tests/kernels/math64/log_table.py            compare with the headers
  python3 -B tests/kernels/math64/log_table.py --write    replace them

A cell is the set of m with the same top 7 bits of the fraction, for 11/16 <= m < 11/8. Its row
holds c, a multiple of 2^-7 or 2^-8 near 1/m, and -ln(c) = hi + lo with hi a multiple of 2^-42. The
choice of c makes c*m - 1 exact in binary64 and less than 2^-7. The two cells on each side of m = 1 have
c = 1 where that is possible.
"""

import argparse
import re
import sys
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path

HEADERS = Path(__file__).resolve().parents[3] / "kernels/math64"
getcontext().prec = 120


def cell(i):
    """The least m of the cell, and the first m after it."""
    scale = Fraction(1, 256) if i >= 48 else Fraction(1, 128)
    return (128 + i) * scale, (129 + i) * scale


def center(i):
    lo, hi = cell(i)
    unit = 128 if i >= 48 else 256
    top = lambda j: max(abs(Fraction(j, unit) * m - 1) for m in (lo, hi))
    if top(unit) <= Fraction(1, 128):
        return Fraction(1)
    near = round(2 * unit / (lo + hi))
    return Fraction(min(range(near - 2, near + 3), key=top), unit)


def ln(q):
    """As a fraction with an error far below 2^-300."""
    return Fraction((Decimal(q.numerator) / Decimal(q.denominator)).ln())


def split(v, bits):
    """v = hi + lo, with hi a multiple of 2^-bits."""
    hi = Fraction(round(v * 2**bits), 2**bits)
    return hi, Fraction(float(v - hi))


def show(q):
    x = float(q)
    assert Fraction(x) == q
    return re.sub(r"\.?0*p", "p", x.hex()) if q else "0.0"


def table():
    rows = []
    for i in range(128):
        c = center(i)
        hi, lo = split(-ln(c), 42)
        rows.append("    {" + ", ".join(map(show, (c, hi, lo))) + "},")
    return "\n".join(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    two = ln(Fraction(2))
    hi, lo = split(two, 42)
    inverse = 1 / two
    top = Fraction(float(inverse))
    want = {
        "log_core.h": [
            (r"(ASIF_M64_LN_CELLS\[128\]\[3\] = \{\n).*?(\n\};)", table()),
            (r"(#define ASIF_M64_LN2_HI ).*?(\n)", show(hi)),
            (r"(#define ASIF_M64_LN2_LO ).*?(\n)", show(lo)),
        ],
        "log2.h": [
            (r"(#define ASIF_M64_INV_LN2_HI ).*?(\n)", show(top)),
            (
                r"(#define ASIF_M64_INV_LN2_LO ).*?(\n)",
                show(Fraction(float(inverse - top))),
            ),
        ],
    }
    for name, parts in want.items():
        path = HEADERS / name
        old = new = path.read_text()
        for pattern, text in parts:
            new, n = re.subn(
                pattern, lambda m, text=text: m[1] + text + m[2], new, flags=re.DOTALL
            )
            if n != 1:
                sys.exit(f"log_table: {name}: no place for {pattern}")
        if args.write:
            path.write_text(new)
        elif new != old:
            sys.exit(f"log_table: the constants of {name} are not those of this script")
    print("log_table: 128 cells and 4 constants")


if __name__ == "__main__":
    main()
