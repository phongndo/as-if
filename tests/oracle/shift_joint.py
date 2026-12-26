"""Predict the simultaneous signed-shift failures on each binary32 input.

This is a second calculation of the *joint* observations needed to price a
test word. The pilot suggests which sites can fail. Take their control-flow
conditions as hypotheses, split at exponent and dictionary boundaries, and
count signatures on arithmetic progressions. No compiled call or trace is
used to construct this table. The test also rejects any unexpected failure
outside the proposed sites.
"""

from collections import defaultdict
from itertools import pairwise

import cases
import shift_trig as trig
from scalar_words import ENTRY, require
from shift_predictions import BESSEL, EIGHT, INF, ONE, SIGN, SUB
from shift_ranges import residues
from shift_rows import Counts, combine

INDEX = {name: i for i, name in enumerate(ENTRY)}


def shifted(row, offset):
    return Counts(row.count, row.first + offset, row.total + offset * row.count)


def constants():
    table, excluded = trig.constants()
    hard = dict(zip(("sinf", "cosf", "tanf", "sincosf"), excluded, strict=True))
    corrections = list(cases.corrections(cases.SOURCE.read_text()))
    for name in (*BESSEL, "sincf"):
        hard[name] = {x for f, x, _ in corrections if f == name}
    return table, hard


def boundaries(hard):
    points = set(range(0, SIGN + 1, SUB))
    # All remaining interval boundaries are powers of two.
    points.update((1, 0x200001))
    for values in hard.values():
        for x in values:
            require(0 <= x < INF, "expected a magnitude dictionary")
            points.update((x, x + 1))
    return sorted(points)


def high_bit(p, first, step, n):
    """Classify product bit 125 on first + step*i, including its input sum."""
    a, b = p * step, p * (SUB + first % SUB)
    lo, wl, _ = trig.moments(n, a, b, 1 << 126)
    hi, wh, _ = trig.moments(n, a, b + (1 << 125), 1 << 126)
    k, w = hi - lo, wh - wl
    for bit, count, total in ((1, k, w), (0, n - k, trig.triangular(n) - w)):
        if count:
            # Find the first member directly. This needs only a short prefix
            # on these progressions and avoids a second floor calculation.
            i = next(i for i in range(n) if (a * i + b) >> 125 & 1 == bit)
            yield bit, Counts(count, first + step * i, first * count + step * total)


def pieces(lo, hi, table):
    """Yield odd rounded sinc index, odd tanpi argument, trig bit and inputs.

    Restrict to a single exponent. The sinc guard needs a non-integer
    rounding to an odd integer. For low exponents its period can be huge,
    so count residue intervals directly. Only seven overlapping exponents
    require intersecting such an interval with the trig product test.
    """
    e = lo // SUB
    if e < 126 or e == 255:
        yield False, False, False, Counts(hi - lo, lo, (hi - lo) * (hi + lo - 1) // 2)
        return
    if e < 142:
        d = 1 << (150 - e)
        base = (e - 1) * SUB
        cuts = [0, d // 2 + 1, d, d + 1, 3 * d // 2, 2 * d]
        for k, (a, b) in enumerate(pairwise(cuts)):
            hits = residues(lo - base, hi - base, 2 * d, a, b)
            if hits:
                yield k % 2 == 1, False, False, shifted(hits, base)
        return

    # For large exponents m is congruent to the raw magnitude mod 2*d.
    # At e=149 the only non-integers are ties. At e=150 tanpi tests parity.
    period = 1 << (151 - e) if e <= 148 else (2 if e == 150 else 1)
    p = int.from_bytes(b"".join(x.to_bytes(4, "big") for x in table), "big")
    p = (p >> (312 - e)) % (1 << 128)
    for start in range(lo, min(hi, lo + period)):
        r = start % period
        odd = e <= 148 and period < 4 * r < 3 * period and 2 * r != period
        for high, row in high_bit(p, start, period, len(range(start, hi, period))):
            yield odd, e == 150 and bool(r), high, row


def signature(table, hard, x, sign, odd, parity, high):
    """One failure signature. Counts of passing sites are checked separately."""
    rows = []

    def add(name, neg=0, over=0):
        if neg or over:
            rows.append((INDEX[name], neg, over))

    if 0 < x < ONE:
        add("cbrtf", neg=1 << 43)
    if sign:
        if x == 0:
            add("tgammaf", over=1 << 87)
        if 0x200001 <= x < SUB:
            add("tgammaf", over=1 << 88)
        if SUB <= x < 0x25000000:
            add("tgammaf", over=1 << 90)
    if SUB <= x < 0x1C000000:
        add("seluf", neg=1 << (153 if sign else 149))
    if 0x20800000 <= x < 0x39000000:
        add("logcoshf", neg=1 << 160)
        add("coshm1f", neg=1 << 171)
    if odd and x not in hard["sincf"]:
        add("sincf", over=1 << 124)
    if parity:
        add("tanpif", over=1 << 37)
    if EIGHT <= x < INF:
        add("rcbrtf", neg=1 << 85)
        index, shift = divmod(x // SUB - 120, 32)

        def window(size, site):
            digits = table[index : index + size] if shift else []
            bit = 1 << site
            return (
                bit if any(m >= SIGN for m in digits) else 0,
                bit if any(m < SIGN <= m << shift for m in digits) else 0,
            )

        neg, over = window(5, 96)
        for name in BESSEL:
            if x not in hard[name] and (not sign or name.startswith("j")):
                add(name, neg, over | (1 << 101))
        if x >= trig.START:
            neg, over = window(4, 10)
            for entry in trig.ENTRIES:
                name = ENTRY[entry]
                if x not in hard[name]:
                    add(name, neg, over | (high << 11))
    return tuple(sorted(rows))


def predictions():
    table, hard = constants()
    rows = defaultdict(list)
    for lo, hi in pairwise(boundaries(hard)):
        parts = list(pieces(lo, hi, table))
        require(
            combine([p[-1] for p in parts])
            == Counts(hi - lo, lo, (hi - lo) * (hi + lo - 1) // 2),
            f"incomplete interval at {lo:08x}",
        )
        for odd, parity, high, piece in parts:
            for sign in (0, SIGN):
                key = signature(table, hard, piece.first, sign, odd, parity, high)
                rows[key].append(shifted(piece, sign))
    return {key: combine(parts) for key, parts in rows.items()}


def projected(observations):
    # Preserve negative and overflow separately even if the verdict is the same.
    rows = defaultdict(list)
    for batch, counts in observations.batches.items():
        key = tuple((e, t.negative, t.overflow) for e, t in batch)
        rows[key].append(counts)
    return {key: combine(parts) for key, parts in rows.items()}


def verify(observations):
    expected = predictions()
    measured = projected(observations)
    require(set(expected) == set(measured), "joint shift signatures")
    for key, counts in expected.items():
        require(
            measured[key] == counts, f"wrong simultaneous inputs at {counts.first:08x}"
        )
    return len(expected)


if __name__ == "__main__":
    rows = predictions()
    print(f"joint signatures={len(rows)} inputs={sum(p.count for p in rows.values())}")
    for key, part in sorted(rows.items(), key=lambda row: row[1].first):
        print(f"{part.first:08x} {part.count}", *(ENTRY[e] for e, _, _ in key))
