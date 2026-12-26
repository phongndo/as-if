"""Independent input ranges for additional sites, derived after the pilot.

All calculations are over raw inputs. No floating-point kernel or compiled
observer is used. The predictions here supplement the pre-run list in
shift_predictions.py. They are not a second independent experiment.
"""

import cases
from scalar_words import ENTRY, require
from shift_predictions import SIGN, SUB, inputs
from shift_rows import Counts, combine


def prefix(stop, period, a, b):
    """Count and sum integers x in [0,stop) with x mod period in [a,b)."""
    k, r = divmod(stop, period)
    n = b - a
    m = max(0, min(r, b) - a)
    cycles = n * period * k * (k - 1) // 2 + k * n * (a + b - 1) // 2
    tail = m * (2 * k * period + 2 * a + m - 1) // 2
    return k * n + m, cycles + tail


def residues(lo, hi, period, a, b):
    """First element and difference of two prefixes. Empty windows are legal."""
    require(0 <= lo <= hi and 0 <= a <= b <= period, "invalid residue range")
    n, s = prefix(hi, period, a, b)
    p, t = prefix(lo, period, a, b)
    if n == p:
        return None
    start = lo - lo % period
    if lo >= start + b:
        start += period
    return Counts(n - p, max(lo, start + a), s - t)


def sinc(hard, odd):
    """Nonintegral magnitudes in [2^-5,2^23). One integer is d input steps.

    Odd nearest integers have open half-integer endpoints under ties-to-even.
    Skip exact integers, which return early, and dictionary corrections.
    """
    parts = []
    for e in range(-5, 23):
        d = 1 << (23 - e)
        offset = (e + 126) * SUB
        windows = (
            [(2 * d, d // 2 + 1, d), (2 * d, d + 1, 3 * d // 2)] if odd else [(d, 1, d)]
        )
        for period, a, b in windows:
            hits = residues(SUB, 2 * SUB, period, a, b)
            if hits is None:
                continue
            removed = {
                w
                for w in hard
                if SUB <= w - offset < 2 * SUB and a <= (w - offset) % period < b
            }
            first = offset + hits.first
            require(first not in removed, "first sinc input is a correction")
            n = hits.count - len(removed)
            s = hits.total + offset * hits.count - sum(removed)
            parts.append(Counts(2 * n, first, 2 * s + n * SIGN))
    return combine(parts)


def predictions():
    hard = list(cases.corrections(cases.SOURCE.read_text()))
    # These paths assume there is no intervening dictionary match.
    for name, lo, hi in (
        ("tgammaf", 0x200001, 0x25000000),
        ("y1f", 1, 0x32800000),
        ("seluf", SUB, 0x1C000000),
        ("logcoshf", 0x20800000, 0x39000000),
        ("coshm1f", 0x20800000, 0x39000000),
    ):
        require(
            not any(f == name and lo <= w % SIGN < hi for f, w, _ in hard),
            f"correction in {name} interval",
        )
    for line, lo, hi in ((4254, 0x200001, SUB), (4257, SUB, 0x25000000)):
        negative = inputs(range(lo + SIGN, hi + SIGN), signed=False)
        yield "tgammaf", line, (inputs(range(lo, hi)), None, negative)

    # y1f requires normalized mantissa 1.0 + 0x40a608 / 2^23 and
    # -129 <= exponent <= -27. The significand has three trailing zeros.
    y1 = [(e * SUB + 0x40A608) for e in range(1, 101)]
    y1 += [(SUB + 0x40A608) >> k for k in range(1, 4)]
    yield "y1f", 5133, (Counts(len(y1), min(y1), sum(y1)), None, None)
    sinc_hard = {w for f, w, _ in hard if f == "sincf"}
    yield "sincf", 6104, (sinc(sinc_hard, False), None, sinc(sinc_hard, True))

    for line, sign in ((7170, 0), (7197, SIGN)):
        selu = inputs(range(SUB + sign, 0x1C000000 + sign), signed=False)
        yield "seluf", line, (selu, selu, None)
    interval = inputs(range(0x20800000, 0x39000000))
    for name, line in (("logcoshf", 7441), ("coshm1f", 8108)):
        yield name, line, (interval, interval, None)


def locate(sites, name, line):
    # tgammaf has two shifts on line 4254. Only sx << 31 sets the sign.
    left, right = {
        "tgammaf": ("sx", "31"),
        "y1f": ("(uint32_t)(-ex)", "23"),
        "sincf": ("n_odd", "31"),
        "seluf": ("(uint32_t)e", "23"),
        "logcoshf": ("(uint32_t)(2 * e - 1)", "23"),
        "coshm1f": ("(uint32_t)(2 * e - 1)", "23"),
    }[name]
    choices = [
        i
        for i, (f, width, row, _, a, b) in enumerate(sites)
        if (f, width, row, a, b) == (f"as_if_{name}_cr", 32, line, left, right)
    ]
    require(len(choices) == 1, f"missing or duplicated {name}:{line} shift")
    return choices[0]


def verify(sites, observations):
    checked = 0
    for name, line, expected in predictions():
        i = locate(sites, name, line)
        rows = [
            (t, counts)
            for (entry, t), counts in observations.entries.items()
            if (t.reached >> i) & 1 and ENTRY[entry] == name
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
    for name, line, values in predictions():
        print(name, line, *(0 if part is None else part.count for part in values))
