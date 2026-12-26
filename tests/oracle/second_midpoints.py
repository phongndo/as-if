"""Independent rounding witnesses for the six algebraic binary32 functions.

The native midpoint path tests polynomial inequalities. Here we bracket
each root by consecutive multiples of 2^-150. Every binary32 midpoint
(including the underflow and overflow thresholds) is on that grid.
The resulting comparisons are exact even if the result is irrational.
No candidate output, correction table or stored oracle data is used.
"""

import subprocess
from fractions import Fraction
from io import BytesIO
from itertools import zip_longest
from math import isqrt
from pathlib import Path

NAMES = ("softsignf", "rcbrtf", "rsqrt1pf", "sqrt1pm1f", "hypot1f", "lorentz_gammaf")
SIGN = 1 << 31
ONE = 0x3F800000
INF = 0x7F800000
GRID = 1 << 150


def units(word):
    """Magnitude in grid units. INF denotes the virtual successor 2^128."""
    exponent, fraction = divmod(word, 1 << 23)
    return ((1 << 23) + fraction) << exponent if exponent else fraction << 1


def bracket(value, degree):
    """Twice the grid coordinate for an exact root, otherwise an odd proxy."""
    numerator = value.numerator * GRID**degree
    denominator = value.denominator
    integer = numerator // denominator
    if degree == 1:
        q = integer
    elif degree == 2:
        q = isqrt(integer)
    else:
        q = 0
        for bit in reversed(range((integer.bit_length() + 2) // 3)):
            trial = q | (1 << bit)
            if trial**3 <= integer:
                q = trial
    lower = q**degree * denominator
    if not lower <= numerator < (q + 1) ** degree * denominator:
        raise ValueError("root outside grid cell")
    return 2 * q + (lower != numerator)


def result(name, word):
    """Signed proxy in half-grid units. None means a special input."""
    mag = word & (SIGN - 1)
    if not 0 < mag < INF:
        return None
    a = Fraction(units(mag), GRID)
    x = -a if word & SIGN else a
    sign = -1 if x < 0 else 1
    if name == "softsignf":
        return sign * bracket(a / (1 + a), 1)
    if name == "rcbrtf":
        return sign * bracket(1 / a, 3)
    if name == "rsqrt1pf":
        return None if x <= -1 else bracket(1 / (1 + x), 2)
    if name == "sqrt1pm1f":
        return None if x < -1 else bracket(1 + x, 2) - 2 * GRID
    if name == "hypot1f":
        return bracket(1 + x * x, 2)
    if name == "lorentz_gammaf":
        return None if a >= 1 else bracket(1 / (1 - x * x), 2)
    raise ValueError(name)


def nearest(y):
    """Select the two bracketing binary32 words before breaking ties."""
    a, b = 0, INF
    while a + 1 < b:
        mid = (a + b) // 2
        if 2 * units(mid) <= abs(y):
            a = mid
        else:
            b = mid
    cut = units(a) + units(b)
    even = a if a % 2 == 0 else b
    chosen = even if abs(y) == cut else a if abs(y) < cut else b
    return chosen | (SIGN if y < 0 else 0)


def compare(y, candidate):
    """Signs relative to the two adjacent midpoints of the absolute word."""
    word = candidate & (SIGN - 1)
    center = units(word)

    def relation(side):
        cut = center + units(side)
        return int(abs(y) > cut) - int(abs(y) < cut)

    lo = relation(word - 1) if word else 1
    hi = relation(word + 1)
    sign = bool(candidate & SIGN) == (y < 0)
    inside = lo >= 0 and hi <= 0 and (word % 2 == 0 or (lo, hi) == (1, -1))
    return lo, hi, int(sign and inside)


def inputs():
    # Every exponent transition and each neighbor, plus a dispersed mantissa
    # in each binade. Include both NaN classes and the cancellation region.
    values = {2, 3, 0x8021, 0x400000, 0x3F7FFFFE, 0x7FC00000, 0x7FFFFFFF}
    for e in range(256):
        base = e << 23
        fraction = (e + 1) * 0x4F1BBD % (1 << 23)
        values.update((max(0, base - 1), base, base + 1, base | fraction))
    # Start with the small softsign input for which two precision requests
    # can give identical approximations despite a nonzero error.
    first = 0x80008021
    return [first, *sorted((values | {SIGN | x for x in values}) - {first})]


def candidates(word, y):
    values = {0, SIGN, INF, INF + 1, 0x7FC00000}
    values |= {SIGN | x for x in values}
    if y is not None:
        rounded = nearest(y)
        sign, mag = rounded & SIGN, rounded & (SIGN - 1)
        values.add(rounded ^ SIGN)
        for m in (mag - 1, mag, mag + 1, 1, 0x00800000, ONE, INF - 1):
            if 0 <= m < INF:
                values.add(sign | m)
    return [word, *sorted(values - {word})]


def panel():
    """Count inputs by (function, x) and rows by (function, x, candidate).

    Ties count inputs. Outside and nonfinite rows are separate from finite
    accepted and rejected comparisons.
    """
    request, expected = bytearray(), bytearray()
    counts = {
        "inputs": 0,
        "rows": 0,
        "outside": 0,
        "nonfinite": 0,
        "accepted": 0,
        "rejected": 0,
    }
    ties = set()
    for name in NAMES:
        for x in inputs():
            y = result(name, x)
            counts["inputs"] += 1
            accepted = []
            for candidate in candidates(x, y):
                counts["rows"] += 1
                prefix = f"{name} {x:08x} {candidate:08x}"
                if y is None:
                    suffix = "outside"
                    counts["outside"] += 1
                elif (candidate & (SIGN - 1)) >= INF:
                    suffix = "nonfinite"
                    counts["nonfinite"] += 1
                else:
                    lo, hi, ok = compare(y, candidate)
                    suffix = f"lower={lo} upper={hi} accept={ok}"
                    counts["accepted" if ok else "rejected"] += 1
                    if ok:
                        accepted.append(candidate)
                    if lo == 0 or hi == 0:
                        ties.add((name, x))
                request.extend(f"{prefix}\n".encode("ascii"))
                expected.extend(f"{prefix} {suffix}\n".encode("ascii"))
            if y is not None and accepted != [nearest(y)]:
                raise ValueError(f"nonunique rounding at {name} {x:08x}")
    # sqrt(1 + (2048 - 2^-13)^2) = 2048 + 2^-13, exactly halfway.
    if ties != {("hypot1f", 0x44FFFFFF), ("hypot1f", 0xC4FFFFFF)}:
        raise ValueError(f"unexpected midpoint inputs {ties}")
    counts["ties"] = len(ties)
    return bytes(request), bytes(expected), counts


def check(program: Path) -> dict[str, int]:
    request, expected, counts = panel()
    run = subprocess.run(
        [str(program), "midpoints"], input=request, capture_output=True, check=False
    )
    if run.returncode or run.stderr:
        raise ValueError(
            f"midpoints status {run.returncode}, stderr {run.stderr[:256]!r}"
        )
    if run.stdout != expected:
        for i, (got, want) in enumerate(
            zip_longest(BytesIO(run.stdout), BytesIO(expected)), 1
        ):
            if got != want:
                raise ValueError(f"midpoints row {i} expected {want!r}, got {got!r}")
        raise ValueError("midpoints output mismatch")
    return counts
