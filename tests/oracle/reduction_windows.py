"""Integer stability intervals for the two pre-sign Payne-Hanek slices.

Each line from --rows is W E C L U mL mU countL countU s. A displacement
in [-L,U] preserves every quotient floor(m*C/2^s). The two witnesses are
the first mantissas to disagree at -L-1 and U+1 respectively. The counts
are numbers of disagreeing mantissas at those same displacements.

The observation is the low W-s bits of the quotient, before sign handling
or subsequent arithmetic. All counts refer to the full mantissa interval,
independently of which inputs might bypass a reduction in a caller.

No other W-bit value preserves all slices. Write T=2^W and R=T/Q.
If a displacement D preserves them, the quotient differences are multiples
of R and differ from m*D/Q by less than one. Subtracting two consecutive
cases puts D within 2Q of some h*T. After translating the replacement by
-h*T, all differences are still multiples of R and smaller than 2*STOP+1
in magnitude, hence zero. Equality of floors confines the translated
replacement to [0,T), so h=0 and the ordinary floor bounds are exact.
"""

import argparse
import re
from collections.abc import Callable
from pathlib import Path
from typing import NamedTuple

HEADER = Path(__file__).resolve().parents[2] / "kernels/x86_64/math_core_cr.h"
FIRST, STOP = 1 << 23, 1 << 24


class Window(NamedTuple):
    width: int
    exponent: int
    value: int
    lower: int
    upper: int
    first_lower: int
    first_upper: int
    count_lower: int
    count_upper: int
    shift: int


def table_bits() -> str:
    """Keep all 320 bits, including the leading zero word."""
    body = re.findall(
        r"static const uint32_t ASIF_TWO_OVER_PI_WORDS\[10\]\s*=\s*\{([^{}]*)\};",
        HEADER.read_text(encoding="utf-8"),
    )
    if len(body) != 1:
        raise ValueError("expected one 2/pi table")
    words = [w.strip() for w in body[0].strip().rstrip(",").split(",")]
    if len(words) != 10 or not all(
        re.fullmatch(r"0x[0-9a-fA-F]{8}u", w) for w in words
    ):
        raise ValueError("expected ten uint32_t literals")
    return "".join(f"{int(w[:-1], 16):032b}" for w in words)


def floor_sum(n: int, q: int, a: int, b: int) -> int:
    """Sum floor((a*i+b)/q) over 0 <= i < n by transposing the lattice."""
    total = 0
    while True:
        slope, a = divmod(a, q)
        intercept, b = divmod(b, q)
        total += slope * n * (n - 1) // 2 + intercept * n
        height = a * n + b
        if height < q:
            return total
        n, b = divmod(height, q)
        a, q = q, a


def _first(lo: int, hi: int, predicate: Callable[[int], bool]) -> int:
    """Find the first true integer, given a false lo and a true hi."""
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if predicate(mid):
            hi = mid
        else:
            lo = mid
    return hi


def margins(
    c: int, q: int, start: int = FIRST, stop: int = STOP
) -> tuple[int, int, int, int, int, int]:
    """Return the six boundary, witness and count fields for one window."""
    if not 0 < start < stop <= q:
        raise ValueError("mantissas must be positive and smaller than q")

    def total(end: int, change: int) -> int:
        slope = c % q + change
        return floor_sum(end - start, q, slope, start * slope)

    base = total(stop, 0)

    def edge(sign: int) -> tuple[int, int, int]:
        # At the upper bound m=stop-1 has moved by at least one quotient.
        # All changes have the same sign, so the sum cannot hide any loss.
        bound = (q - 1) // (stop - 1) + 1
        step = _first(0, bound, lambda t: total(stop, sign * t) != base)
        delta = sign * step
        m = _first(start, stop, lambda end: total(end, delta) != total(end, 0)) - 1
        # The previous displacement changed nothing. Since m < q, this
        # next unit can move each quotient by at most one, visible even
        # after projection to the low bits.
        count = sign * (total(stop, delta) - base)
        rem = m * c % q
        room = rem if sign < 0 else q - 1 - rem
        if room // m != step - 1 or not 1 <= count <= stop - start:
            raise ValueError("bad first-disagreement witness")
        return step - 1, m, count

    left, ml, nl = edge(-1)
    right, mu, nu = edge(1)
    return left, right, ml, mu, nl, nu


def rows() -> list[Window]:
    bits = table_bits()
    result = []
    for width, shift, low in ((128, 62, 142), (160, 32, 130)):
        for exponent in range(low, 255):
            start = exponent - 120
            c = int(bits[start : start + width], 2)
            result.append(Window(width, exponent, c, *margins(c, 1 << shift), shift))
    return result


def prefix(row: Window, *, arbitrary: bool) -> int:
    """Least prefix preserving the slice with a zero or arbitrary suffix."""
    c = row.value
    mask = (1 << (row.width - row.shift)) - 1
    for kept in range(row.width + 1):
        tail = (1 << (row.width - kept)) - 1
        if (c & tail) > row.lower:
            other = c & ~tail
        elif arbitrary and tail - (c & tail) > row.upper:
            other = c | tail
        else:
            return kept
        # For large displacements a changed floor alone does not exclude
        # wraparound. Exhibit a changed *slice* for each shorter prefix.
        if not any(
            ((m * c >> row.shift) ^ (m * other >> row.shift)) & mask
            for m in (FIRST, FIRST + 1, row.first_lower, row.first_upper)
        ):
            raise ValueError(f"missing prefix counterexample for {row} at {kept}")
    raise ValueError("the full window must work")


def self_test() -> int:
    """Literal minima and complete first-failure sets on small domains."""
    cases = 0
    for q in range(2, 33):
        for c in range(2 * q):
            for a, b in {(1, q), (1, 2), (q - 1, q), (q // 2, q)}:
                ms = range(a, b)
                left = min(m * c % q // m for m in ms)
                right = min((q - 1 - m * c % q) // m for m in ms)
                down = [m for m in ms if m * (c - left - 1) // q != m * c // q]
                up = [m for m in ms if m * (c + right + 1) // q != m * c // q]
                want = (left, right, down[0], up[0], len(down), len(up))
                if margins(c, q, a, b) != want:
                    raise ValueError(f"wrong margins at {(c, q, a, b)}")
                cases += 1
    # Group all replacements by actual low slices. Check the absence of
    # additional aliases even for large changes in the window value.
    for q in (4, 8, 16):
        r = 4 * q
        groups: dict[tuple[int, ...], list[int]] = {}
        for c in range(q * r):
            slices = tuple(m * c // q % r for m in range(q // 2, q))
            groups.setdefault(slices, []).append(c)
        for group in groups.values():
            for c in group:
                left, right, *_ = margins(c, q, q // 2, q)
                if group != list(range(c - left, c + right + 1)):
                    raise ValueError(f"unexpected projected alias at {(q, c)}")
                cases += 1
    return cases


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", action="store_true", help="emit only decimal rows")
    args = parser.parse_args()
    cases = self_test()
    data = rows()
    if args.rows:
        for row in data:
            print(*row)
        return
    print(f"Checked {cases} small cases and {len(data)} reduction windows")
    for width, family in ((128, "trig"), (160, "Bessel"), (0, "shared")):
        group = [r for r in data if not width or r.width == width]
        for arbitrary in (False, True):
            kept = [(r.exponent - 120, prefix(r, arbitrary=arbitrary)) for r in group]
            end = max(start + length for start, length in kept if length)
            suffix = "arbitrary" if arbitrary else "zero"
            detail = f" window_prefix={max(n for _, n in kept)}" if width else ""
            print(f"{family} suffix={suffix} table_prefix={end}{detail}")


if __name__ == "__main__":
    main()
