"""Replay information loss from a canonical binary32 midpoint stream.

One input is an unordered positive magnitude pair at a physical scale.
For each observed binary64 root or sum, an optimal decoder picks the
more frequent binary32 answer. Its unavoidable errors are the minority
count, including the cost of a split vote. The sum determines the root.

The stream is ordered by denominator, so each insertion changes a suffix
of physical scales. No sorting or expansion by scale is necessary. With
32-bit unsigned counters, the paged table uses at most 136 MiB. This
checks the supplied hits. Completeness requires the separate enumeration.
"""

from array import array
from dataclasses import asdict, dataclass
from pathlib import Path
from struct import Struct

P = 1 << 24
ROW = Struct("<4I")
PAGE = 1 << 14


def _observe(d: int, n: int, k: int, x: int) -> tuple[bool, bool]:
    """Return (correct upper answer, rounded sum equal to midpoint squared)."""
    if not (
        0 <= d <= 11
        and d != 1
        and 0 < n < P
        and n & 1
        and P < k < 2 * P
        and k & 1
        and 0 < x < k
        and (x % 2 == 0 or (d and x < P))
        and (not d or x << d > n)
    ):
        raise ValueError(f"noncanonical legs {(d, n, k, x)}")

    # The products are exact. Round the complete sum to 53 significant
    # bits on the common integer grid, independently of the hit criteria.
    scale = 2 * d
    exact = (x * x << scale) + n * n
    target = k * k << scale
    if (exact == target) != (d == 0):
        raise ValueError(f"inconsistent tie {(d, n, k, x)}")
    rounded = exact
    drop = exact.bit_length() - 53
    if drop > 0:
        unit = 1 << drop
        q, r = divmod(exact, unit)
        rounded = (q + (2 * r > unit or (2 * r == unit and q % 2 == 1))) << drop

    # The wide root bounds are k ± 2^-29. Their squares have odd
    # numerators over 2^58, so equality is impossible on this grid.
    center = k << 29
    if not (center - 1) ** 2 < rounded << (58 - scale) < (center + 1) ** 2:
        raise ValueError(f"wide root misses midpoint {(d, n, k, x)}")
    upper = exact > target or (exact == target and k % 4 == 3)
    # A noncentral sum fixes the correct direction. At this magnitude
    # the only possible nonzero displacement is one step of 1/16.
    if rounded != target and (
        abs(rounded - target) * 16 != 1 << scale or (rounded > target) != upper
    ):
        raise ValueError(f"unexpected rounded sum {(d, n, k, x)}")
    return upper, rounded == target


@dataclass
class _Loss:
    # The first four fields count distinct observations, the rest pairs.
    lower: int = 0
    upper: int = 0
    both: int = 0
    forced_wrong: int = 0
    pairs: int = 0
    ambiguous: int = 0
    errors: int = 0
    minimum: int = 0

    def _pure(self, up: bool, wrong: bool, change: int) -> None:
        if up:
            self.upper += change
        else:
            self.lower += change
        if wrong:
            self.forced_wrong += change

    def insert(self, same: int, other: int, up: bool, wrong: bool, copies: int) -> None:
        """Change in the totals when one pair is added at each affected scale."""
        self.pairs += copies
        if wrong:
            self.errors += copies
        if same < other:
            self.minimum += copies
        if other:
            self.ambiguous += copies
            if not same:
                # All earlier opposite answers now also become ambiguous.
                self.ambiguous += copies * other
                self.both += copies
                self._pure(not up, not wrong, -copies)
        elif not same:
            self._pure(up, wrong, copies)


def loss(path: Path) -> dict[str, dict[str, int]]:
    """Read increasing little-endian (d, n, k, X) and return both views."""
    root, sums = _Loss(), _Loss()
    # The normalized odd midpoint and physical exponent identify the root.
    # There are 2^23 odd k. For fixed k, each (d,n) allows at most one x,
    # so even 11 * 2^23 fits in each unsigned counter.
    counter = "I" if array("I").itemsize >= 4 else "L"
    pages: dict[int, tuple[array[int], bytearray]] = {}
    previous = None
    with path.open("rb") as source:
        while block := source.read(PAGE * ROW.size):
            if len(block) % ROW.size:
                raise ValueError("partial midpoint record")
            for row in ROW.iter_unpack(block):
                if previous is not None and row <= previous:
                    raise ValueError(f"midpoint stream out of order at {row}")
                previous = row
                d, n, k, x = row
                up, central = _observe(d, n, k, x)
                wrong = up != (k % 4 == 3)

                # Every previous row for k is active at all j = d+1..253.
                # Store the two answer counts for each of root and central
                # sum, plus a presence bit for each possible outer sum.
                copies = 253 - d
                page, slot = divmod((k - P) // 2, PAGE)
                if page not in pages:
                    pages[page] = (array(counter, [0]) * (4 * PAGE), bytearray(PAGE))
                counts, seen = pages[page]
                i = 4 * slot + up
                root.insert(counts[i], counts[i ^ 1], up, wrong, copies)
                counts[i] += 1
                if central:
                    i += 2
                    sums.insert(counts[i], counts[i ^ 1], up, wrong, copies)
                    counts[i] += 1
                else:
                    flag = 1 << up
                    sums.insert(seen[slot] & flag, 0, up, wrong, copies)
                    seen[slot] |= flag
    if previous is None:
        raise ValueError("empty midpoint stream")
    return {"root": asdict(root), "sum": asdict(sums)}
