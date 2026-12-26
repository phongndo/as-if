"""Predict the three Payne-Hanek shift traces without a sweep or archive.

Use the pinned scalar header's magnitude tests, integer product and hard
tables. Under the observer's two's-complement casts, a negative left operand
and a positive signed overflow can occur at different iterations of one
site. A call records their union by category. The two sincosf components
share a trace. No claim about accuracy of the returned floats is needed.

Run from the repository root with python3 -BO tests/oracle/shift_trig.py.
"""

import re
from collections import defaultdict
from itertools import product

import cases
from scalar_words import ENTRY, require
from shift_rows import Counts, Observations, Trace, combine

from tools.math32_history import before_shift

N = 1 << 23
SIGN = 1 << 31
START, INF = 142 * N, 255 * N
ENTRIES = tuple(ENTRY.index(s) for s in ("sinf", "cosf", "tanf", "sincosf"))
OWNER = "asif_mc_payne_hanek"
SITES = {
    10: (OWNER, 32, 505, 42, "w[i]", "bs"),
    11: (OWNER, 64, 516, 57, "(uint64_t)(acc[1] & 0x3fffffffu)", "34"),
    12: (OWNER, 64, 516, 84, "(uint64_t)acc[2]", "2"),
}
WINDOW, HIGH, LOW = (1 << i for i in SITES)
ABSENT = Trace(0, 0, 0)


def triangular(n):
    return n * (n - 1) // 2


def moments(n, a, b, m):
    """Sum f, i*f and f*f for f=floor((a*i+b)/m) over 0 <= i < n."""
    slope, a = divmod(a, m)
    offset, b = divmod(b, m)
    indices = triangular(n)
    squares = indices * (2 * n - 1) // 3
    s = w = q = 0
    height = (a * (n - 1) + b) // m if n else 0
    if height:
        # After removing the affine part, level j+1 starts at index
        # g(j) = ceil((m*(j+1)-b)/a). The new modulus a is smaller.
        # Each level adds 1 to f, i to i*f, and 2*j+1 to f*f.
        start, weighted, squared = moments(height, m, m - b + a - 1, a)
        s = n * height - start
        w = indices * height - (squared - start) // 2
        q = n * height**2 - 2 * weighted - start
    return (
        s + slope * indices + offset * n,
        w + slope * squares + offset * indices,
        q
        + 2 * (slope * w + offset * s)
        + slope**2 * squares
        + 2 * slope * offset * indices
        + offset**2 * n,
    )


def bit_counts(p, n):
    """Population and index sum in both classes of bit 125 of p*(N+i)."""
    # Adding half the modulus increments the quotient exactly on the upper half.
    lo, wl, _ = moments(n, p, p * N, 1 << 126)
    hi, wh, _ = moments(n, p, p * N + (1 << 125), 1 << 126)
    count, total = hi - lo, wh - wl
    return (n - count, triangular(n) - total), (count, total)


def constants():
    data = cases.SOURCE.read_bytes()
    # Check the live header against the existing source pin. This binds the
    # hand-derived control flow and product layout as well as the literals.
    before_shift(cases.SOURCE, data)
    source = data.decode()
    raw = source.split("ASIF_TWO_OVER_PI_WORDS[10] = {")[1].split("};")[0]
    words = [int(x, 16) for x in re.findall(r"0x([\da-f]{8})u", raw)]
    require(len(words) == 10, "short Payne-Hanek constant")
    tables = list(cases.corrections(source))
    omit = []
    for name in ("SIN", "COS", "TAN"):
        hits = {x for f, x, _ in tables if f == name.lower() + "f" and START <= x < INF}
        # A hard-table row bypasses reduction only if both Bloom screens pass.
        for k, multiplier in enumerate((0x9E3779B1, 0x85EBCA6B), 1):
            marker = rf"\bASIF_BLOOM{k}_{name}\b"
            raw = re.split(marker, source, maxsplit=1)[1].split(";")[0]
            masks = [int(x, 16) for x in re.findall(r"0x([\da-f]+)ULL", raw)]
            shift = 26 if name == "TAN" else 24
            require(len(masks) * 64 == 1 << (32 - shift), "wrong Bloom size")
            for x in hits:
                bit = ((x * multiplier) % (1 << 32)) >> shift
                require(masks[bit // 64] >> (bit % 64) & 1, f"missed {name} {x:08x}")
        omit.append(hits)
    omit.append(omit[0] & omit[1])
    return words, omit


def both_signs(count, first, total):
    return Counts(2 * count, first, 2 * total + SIGN * count)


def groups(words, omit):
    """Partition magnitudes once, splitting out the sparse corrections."""
    yield (
        (ABSENT,) * 4,
        both_signs(
            START + SIGN - INF,
            0,
            triangular(START) + triangular(SIGN) - triangular(INF),
        ),
    )
    table = int.from_bytes(b"".join(x.to_bytes(4, "big") for x in words), "big")
    hard = set.union(*omit)
    for exponent in range(142, 255):
        base = exponent * N
        wi, bs = divmod(exponent - 120, 32)
        # The ternary skips the window shift entirely for bs=0. There
        # are four left operands even though the loop reads five words.
        left = words[wi : wi + 4] if bs else []
        reached = HIGH | LOW | (WINDOW if left else 0)
        negative = WINDOW if any(x >= SIGN for x in left) else 0
        overflow = WINDOW if any(x < SIGN <= x << bs for x in left) else 0
        # Take 128 bits after skipping exponent-120 of the 320 bits.
        # acc[1] holds product bits 96..127. Its low 30 bits shifted by
        # 34 overflow iff product bit 125 is set. acc[2] << 2 always fits.
        p = (table >> (312 - exponent)) % (1 << 128)
        for bit, (count, total) in enumerate(bit_counts(p, N)):
            trace = Trace(reached, negative, overflow | (HIGH if bit else 0))
            total += base * count
            for x in hard:
                if x // N == exponent and (p * (N + x - base) >> 125) & 1 == bit:
                    count -= 1
                    total -= x
                    calls = tuple(ABSENT if x in hits else trace for hits in omit)
                    yield calls, both_signs(1, x, x)
            # The first occurrence needs only a short literal prefix here.
            first = next(
                base + i
                for i in range(N)
                if base + i not in hard and (p * (N + i) >> 125) & 1 == bit
            )
            yield (trace,) * 4, both_signs(count, first, total)


def predictions():
    entries, batches = defaultdict(list), defaultdict(list)
    for traces, part in groups(*constants()):
        calls = tuple(zip(ENTRIES, traces, strict=True))
        for call in calls:
            entries[call].append(part)
        batches[tuple((e, t) for e, t in calls if t.bad)].append(part)
    return Observations(
        {k: combine(v) for k, v in entries.items()},
        {k: combine(v) for k, v in batches.items()},
        {},
    )


def verify(sites, observations: Observations):
    """Check full traces and their joint failure projection, including input sums."""
    owners = {i: tuple(row) for i, row in enumerate(sites) if row[0] == OWNER}
    require(owners == SITES, "changed Payne-Hanek shifts")
    expected = predictions()
    actual = {}
    for (entry, trace), counts in observations.entries.items():
        if entry in ENTRIES:
            actual[entry, trace] = counts
        else:
            require(not trace.reached & (WINDOW | HIGH | LOW), "extra trig caller")
    for key, answer in expected.entries.items():
        observed = actual.pop(key, None)
        require(
            answer == observed,
            f"trig {ENTRY[key[0]]} {key[1]} expected {answer}, saw {observed}",
        )
    require(not actual, "extra trig trace")
    parts = defaultdict(list)
    for batch, counts in observations.batches.items():
        parts[tuple((e, t) for e, t in batch if e in ENTRIES)].append(counts)
    projected = {key: combine(rows) for key, rows in parts.items()}
    require(projected == expected.batches, "trig joint failures")
    return len(expected.entries)


def controls():
    for n, a, b, m in product(range(9), range(17), range(17), range(1, 9)):
        values = [(a * i + b) // m for i in range(n)]
        weighted = sum(i * x for i, x in enumerate(values))
        literal = sum(values), weighted, sum(x * x for x in values)
        require(moments(n, a, b, m) == literal, "Euclidean floor moments")
    # Include exact half, both sides of a wrap, and the largest 128-bit factor.
    for p in (1 << 102, 1 << 125, (1 << 126) - 1, (1 << 128) - 1):
        for bit, answer in enumerate(bit_counts(p, 257)):
            hits = [i for i in range(257) if (p * (N + i) >> 125) & 1 == bit]
            require(answer == (len(hits), sum(hits)), "literal product disagreement")
    expected = predictions()
    sites = [SITES.get(i, ("other",)) for i in range(13)]
    verify(sites, expected)

    def reject(rows, entries, batches, reason):
        try:
            verify(rows, Observations(entries, batches, {}))
        except ValueError as exc:
            require(str(exc).startswith(reason), f"wrong control failure {exc}")
            return
        raise ValueError(f"accepted bad {reason}")

    entries, batches = expected.entries, expected.batches
    reject(sites[:-2] + sites[-2:][::-1], entries, batches, "changed Payne-Hanek")
    # Suppressing both calls on a sine-only hard hit changes the paired row.
    key = ENTRIES[-1], ABSENT
    wrong = {**entries, key: entries[ENTRIES[0], ABSENT]}
    reject(sites, wrong, batches, "trig sincosf")
    counts = entries[key]
    for field in ("first", "total"):
        wrong = {**entries, key: counts._replace(**{field: getattr(counts, field) + 1})}
        reject(sites, wrong, batches, "trig sincosf")
    # Preserve the bad mask and unsigned domain totals but conflate a
    # negative-only loop with a loop failing in both categories.
    a = ENTRIES[0], Trace(WINDOW | HIGH | LOW, WINDOW, 0)
    b = ENTRIES[0], Trace(WINDOW | HIGH | LOW, WINDOW, WINDOW)
    wrong = {**entries, a: entries[b], b: entries[a]}
    reject(sites, wrong, batches, "trig sinf")
    reject(sites, entries, {k: v for k, v in batches.items() if k}, "trig joint")
    return expected


if __name__ == "__main__":
    expected = controls()
    print("entry bypass reached_safe window_only high_only both")
    for entry in ENTRIES:
        rows = {t: c for (e, t), c in expected.entries.items() if e == entry}
        require(combine(rows.values()) == Counts(2**32, 0, triangular(2**32)), "domain")
        bypass = rows.pop(ABSENT).count
        masks = (0, WINDOW, HIGH, WINDOW | HIGH)
        totals = [sum(c.count for t, c in rows.items() if t.bad == m) for m in masks]
        print(ENTRY[entry], bypass, *totals)
    print(f"trig traces={len(expected.entries)} joint={len(expected.batches)}")
