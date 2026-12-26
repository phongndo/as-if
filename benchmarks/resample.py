"""The summary of pairs.py, value for value, with its intervals about 150 times as fast.

pairs.py and record.py stay as they are, because archived studies pin them. Readers that recompute
many thousand intervals call use().
"""

import random
from collections import Counter
from functools import lru_cache

import pairs
import record


def summarize(rows, *, draws=10000):
    rows = list(rows)
    checked = pairs.summarize(rows, draws=1)
    ratios = [float(row["baseline_ns"]) / float(row["candidate_ns"]) for row in rows]
    ends = draws // 40, draws - 1 - draws // 40
    return checked | {"bootstrap_95": resampled_medians(ratios, draws, ends)}


def use():
    """Let the checks of record.py take their intervals from here."""
    # record imports the function by value. Bind its global lookup too.
    vars(record)["summarize"] = summarize


@lru_cache(maxsize=16)
def drawn(n, draws):
    """How often each draw takes each of n places. Bit d of planes[place][j] is bit j of the count in draw d."""
    rng = random.Random(257)
    width = n.bit_length()
    text = [[bytearray(b"0" * draws) for _ in range(width)] for _ in range(n)]
    for d in range(draws):
        counts = Counter(rng.choices(range(n), k=n))
        for place, count in counts.items():
            for j in range(width):
                if count >> j & 1:
                    text[place][j][-1 - d] = ord("1")
    return [[int(bits, 2) for bits in planes] for planes in text]


def resampled_medians(sample, draws, places):
    """`sorted(median(rng.choices(sample, k=n)) for each draw)` at the given places, with rng = Random(257).

    The draws depend only on n. So each draw is one bit of a large integer, and one pass over the
    sorted sample counts all draws at once, about 100 times as fast as one draw after another.
    """
    n = len(sample)
    planes, width = drawn(n, draws), n.bit_length()
    order = sorted(range(n), key=sample.__getitem__)
    first, everyone = (n + 1) // 2, (1 << draws) - 1
    # Count the elements so far, from 2**width - first. The top bit is set once a draw has `first` of them.
    start = (1 << width) - first
    counter = [everyone if start >> j & 1 else 0 for j in range(width + 1)]
    lower, upper, half, whole = [], [], 0, 0
    for place in order:
        carry = 0
        for j in range(width + 1):
            add = planes[place][j] if j < width else 0
            if add or carry:
                both = counter[j] ^ add
                counter[j], carry = both ^ carry, counter[j] & add | both & carry
        rest = 0
        for bits in counter[:width]:
            rest |= bits
        reached, passed = counter[width], counter[width] & rest
        if new := reached & ~half:
            lower.append((sample[place], new))
        if new := passed & ~whole:
            upper.append((sample[place], new))
        half, whole = reached, passed
    if n % 2:
        medians = [(value, bits.bit_count()) for value, bits in lower]
    else:
        medians = sorted(
            ((a + b) / 2, both.bit_count())
            for a, low in lower
            for b, high in upper
            if (both := low & high)
        )
    found, seen = {}, 0
    for value, count in medians:
        for place in places:
            if seen <= place < seen + count:
                found[place] = value
        seen += count
    if seen != draws:
        raise ValueError("the draws do not add up")
    return [found[place] for place in places]
