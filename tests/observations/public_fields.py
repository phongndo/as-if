"""Optimal final message when public fields must be supplied on a schedule.

See real/AsIfReal/Causal.lean and PublicFields.lean. The general model has
arbitrary positive input and output alphabet sizes per stage. The word
example reserves field zero for ordinary positions, with q tags and only
q-1 public labels at marked positions.
"""

import itertools
from collections import Counter
from math import prod

from nan_message import require


def demand(schedule, initial=1):
    n = initial
    for read, emit in schedule:
        n = (n * read + emit - 1) // emit
    return n


def capacity(schedule, final):
    n = final
    for read, emit in reversed(schedule):
        n = n * emit // read
    return n


def encode(symbols, schedule, initial=0):
    state = initial
    fields = []
    for x, (q, p) in zip(symbols, schedule, strict=True):
        if not 0 <= x < q:
            raise ValueError("symbol out of range")
        state, y = divmod(q * state + x, p)
        fields.append(y)
    return fields, state


def decode(fields, schedule, final):
    state = final
    symbols = []
    for y, (q, p) in zip(reversed(fields), reversed(schedule), strict=True):
        if not 0 <= y < p:
            raise ValueError("label out of range")
        state, x = divmod(p * state + y, q)
        symbols.append(x)
    return symbols[::-1], state


def marked(tags, q, defer):
    """Emit each marked field immediately, optionally leaving the first open.

    No need to know the number or positions of the marked tags in advance.
    The equivalent radix step divides state + tag by q-1 and adds its
    quotient to the state. This avoids a wide intermediate product.
    """
    state = 0
    fields = []
    header = None
    p = q - 1
    for x in tags:
        if x is None:
            fields.append(0)
        elif not 0 <= x < q:
            raise ValueError("tag out of range")
        elif defer and header is None:
            state, header = x, len(fields)
            fields.append(None)
        else:
            carry, label = divmod(state + x, p)
            state += carry
            fields.append(1 + label)
    if header is not None:
        state, label = divmod(state, p)
        fields[header] = 1 + label
    return fields, state


def recover(fields, residual, q, defer):
    labels = [u - 1 for u in fields if u]
    if defer and labels:
        labels.append(labels.pop(0))
    schedule = [(q, q - 1)] * len(labels)
    if defer and labels:
        schedule[-1] = (1, q - 1)
    tags, start = decode(labels, schedule, residual)
    if defer and labels:
        if not 0 <= start < q:
            raise ValueError("unused delayed code")
        tags = [start, *tags[:-1]]
    elif start:
        raise ValueError("unused immediate code")
    it = iter(tags)
    return [next(it) if u else None for u in fields]


def prices(t, q=1 << 23):
    if t < 1 or q < 2:
        raise ValueError("at least one mark and two tags required")
    p = q - 1
    return {
        "independent": 1 << t,
        "immediate": demand([(q, p)] * t),
        "header": demand([(q, p)] * (t - 1) + [(1, p)], q),
        "joint": (q**t + p**t - 1) // p**t,
    }


def exhaustive_maps(schedule):
    """Every public strategy. Group inputs by the complete transcript."""
    paths = list(itertools.product(*(range(q) for q, _ in schedule)))
    maps = []
    for i, (_, p) in enumerate(schedule):
        prefixes = sorted({path[: i + 1] for path in paths})
        maps.append(
            [
                dict(zip(prefixes, outputs, strict=True))
                for outputs in itertools.product(range(p), repeat=len(prefixes))
            ]
        )
    best, count = len(paths), 0
    for plan in itertools.product(*maps):
        classes = Counter(
            tuple(table[path[: i + 1]] for i, table in enumerate(plan))
            for path in paths
        )
        best = min(best, max(classes.values()))
        count += 1
    require(best == demand(schedule), "prefix strategy")
    return count


def self_test():
    programs = sum(
        exhaustive_maps(schedule)
        for schedule in (
            [(3, 2), (3, 2)],
            [(3, 2), (2, 3)],
            [(2, 3), (3, 2)],
            [(2, 2), (2, 2), (2, 2)],
        )
    )
    # Six input pairs and six output pairs. A joint bijection exists,
    # but fixing the first symbol early consumes a private bit.
    require(demand([(3, 2), (2, 3)]) == 2, "missed rounding loss")
    tested = 0
    for schedule in itertools.product(((2, 3), (3, 2), (1, 2), (2, 1)), repeat=3):
        for n in (1, 2, 3):
            bound = demand(schedule, n)
            require(
                capacity(schedule, bound - 1) < n <= capacity(schedule, bound),
                "forward and backward disagree",
            )
            # Every public record must use distinct private states.
            seen = set()
            for i in range(n):
                for xs in itertools.product(*(range(q) for q, _ in schedule)):
                    ys, end = encode(xs, schedule, i)
                    require(0 <= end < bound, "overflow")
                    require(decode(ys, schedule, end) == (list(xs), i), "inverse")
                    seen.add((tuple(ys), end))
                    tested += 1
            require(len(seen) == n * prod(q for q, _ in schedule), "collision")
    for q in (2, 3, 4, 8):
        for n in range(5):
            bounds = [prices(t, q) if t else {} for t in range(n + 1)]
            for row in itertools.product([None, *range(q)], repeat=n):
                known = bounds[n - row.count(None)]
                for defer, kind in enumerate(("immediate", "header")):
                    fields, msg = marked(row, q, defer)
                    require(0 <= msg < known.get(kind, 1), "message cost")
                    require(
                        all(
                            (u == 0) == (a is None)
                            for a, u in zip(row, fields, strict=True)
                        ),
                        "mask lost",
                    )
                    require(recover(fields, msg, q, defer) == list(row), "tag loss")
                    tested += 1

    require(
        prices(5, 8) == {"independent": 32, "immediate": 6, "header": 3, "joint": 2},
        "delay gap",
    )
    # A stale bound of one bit cannot represent the third state.
    row = [7] * 5
    labels, state = marked(row, 8, True)
    require(
        state == 2 and recover(labels, state & 1, 8, True) != row, "missing failure"
    )
    for changed, bit in (([2], 1), ([8], 0)):
        try:
            recover(changed, bit, 8, False)
        except ValueError:
            continue
        raise ValueError("accepted unused record")
    q = 1 << 23
    require(
        prices(32, q)
        == {"independent": 1 << 32, "immediate": 33, "header": 2, "joint": 2},
        "32 marked words",
    )
    # All maximal tags drive the state to its upper limit at each step.
    # One more input exhausts two copies of the delayed header alphabet.
    for n in (1, 32, 1024):
        row = [q - 1] * n
        immediate, extra = marked(row, q, False)
        delayed, bit = marked(row, q, True)
        require(extra == n and recover(immediate, extra, q, False) == row, "peak")
        require(delayed[0] == 2 * n - 1 and bit == 1, "last label")
        require(recover(delayed, bit, q, True) == row, "header")
    return programs, tested
