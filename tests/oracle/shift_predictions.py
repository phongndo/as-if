"""Predictions made from input intervals, before examining the full shift run.

These use the actual correction tables and the model bounds in
AsIfReal.CbrtDefined and AsIfReal.BesselGuard. Values count *calls*
containing a site, once per category even if a loop visits it repeatedly.
A single call can be in both failure categories.
"""

import re

import cases
from scalar_words import ENTRY, require
from shift_rows import Counts, combine

SIGN = 1 << 31
INF = 0x7F800000
SUB = 1 << 23
ONE = 0x3F800000
EIGHT = 0x41000000
BESSEL = ("j0f", "j1f", "y0f", "y1f")


def inputs(words, *, signed=True, omit=()):
    """Unsigned word sums for an arithmetic progression of magnitudes."""
    exceptions = {w for w in omit if w in words}
    n = len(words) - len(exceptions)
    first = next(w for w in words if w not in exceptions)
    total = (words[0] + words[-1]) * len(words) // 2 - sum(exceptions)
    return (
        Counts(2 * n, first, 2 * total + n * SIGN)
        if signed
        else Counts(n, first, total)
    )


def window(table, exponent):
    """All five left operands of one window. The low digit is unshifted at bs = 0."""
    index, count = divmod(exponent - 120, 32)
    if count == 0:
        return False, False, False
    xs = table[index : index + 5]
    require(len(xs) == 5, "short reduction window")
    return True, any(x >= SIGN for x in xs), any(x < SIGN <= x << count for x in xs)


def bessel(source):
    raw = source.split("ASIF_TWO_OVER_PI_WORDS[10] = {", 1)[1].split("};", 1)[0]
    table = [int(s, 16) for s in re.findall(r"0x([0-9a-f]+)u", raw)]
    require(len(table) == 10, "changed Payne-Hanek table")
    hard = list(cases.corrections(source))
    for name in BESSEL:
        omit = {x for func, x, _ in hard if func == name and EIGHT <= x < INF}
        parts = [[], [], []]
        both = name.startswith("j")
        for exponent in range(130, 255):
            interval = range(exponent * SUB, (exponent + 1) * SUB)
            hits = inputs(interval, signed=both, omit=omit)
            for flags, hit in zip(parts, window(table, exponent), strict=True):
                if hit:
                    flags.append(hits)
        reach = inputs(range(EIGHT, INF), signed=both, omit=omit)
        # The middle 126 bits are never zero or exactly half a turn.
        # The normalization takes 1..30 places, setting the sign bit.
        yield (name, 4618), tuple(map(combine, parts))
        yield (name, 4646), (None, None, None)
        yield (name, 4651), (reach, None, reach)
        for line in (4642, 4643, 4663):
            yield (name, line), (reach, None, None)


def predictions():
    """Map (function, source line) to reach, negative, positive overflow."""
    finite = inputs(range(1, INF))
    sub = inputs(range(1, SUB))
    return {
        ("cbrtf", 2600): (sub, None, None),
        ("cbrtf", 2611): (finite, None, None),
        ("cbrtf", 2635): (finite, inputs(range(1, ONE)), None),
        ("rcbrtf", 3996): (sub, None, None),
        ("rcbrtf", 4031): (finite, inputs(range(EIGHT, INF)), None),
        ("tgammaf", 4226): (inputs(range(1)), None, Counts(1, SIGN, SIGN)),
        ("tanpif", 2542): (
            inputs(range(0x4B000000, 0x4B800000)),
            None,
            inputs(range(0x4B000001, 0x4B800000, 2)),
        ),
        **dict(bessel(cases.SOURCE.read_text())),
    }


def verify(sites, observations):
    checked = 0
    for (name, line), expected in predictions().items():
        locations = [i for i, row in enumerate(sites) if row[2] == line]
        require(
            len(locations) == (2 if line == 4642 else 1), "unexpected shift locations"
        )
        for i in locations:
            rows = [
                (trace, counts)
                for (entry, trace), counts in observations.entries.items()
                if ENTRY[entry] == name
            ]
            for k, answer in enumerate(expected):
                parts = [counts for t, counts in rows if t[k] & (1 << i)]
                measured = combine(parts) if parts else None
                require(
                    measured == answer,
                    f"{name}:{line} field {k} expected {answer}, saw {measured}",
                )
            checked += 1
    return checked


if __name__ == "__main__":
    for key, values in predictions().items():
        print(*key, *(0 if part is None else part.count for part in values))
