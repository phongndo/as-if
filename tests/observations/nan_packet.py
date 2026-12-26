"""Price a shared word-recovery message when only a few inputs may be NaNs.

The hardware experiments establish individual word relations for particular
builds. This calculation assumes their coordinatewise application. It neither
runs a GPU nor assumes that a packet can switch devices between positions.
"""

import argparse
import itertools
from collections import Counter, defaultdict
from math import comb

from nan_message import Format, low, require, spaces

TAGS = 1 << 23
SIGN = 1 << 31
INF = 0x7F800000
QUIET = 0x400000


def sparse(b, n, r):
    """Packets on a distinguished symbol plus b alternatives, at most r used."""
    if r >= n:
        return (1 + b) ** n
    return sum(comb(n, j) * b**j for j in range(r + 1))


def parity(bits, n, r, k):
    if k >= bits.width:
        return 1
    if k == bits.width - 1:
        return 2 ** min(n, r)
    return sparse(1 << max(0, bits.payload + 1 - k), n, r)


def ceiling(a, b):
    return (a + b - 1) // b


def one(q, n, labels):
    """Smallest m with q <= (labels-1)m + floor((m-1)/n)."""
    return ceiling(1 + n * q, 1 + n * (labels - 1))


def price(d, other, n, r):
    # Take the maximum of other**a * C(d,n-a,r-a). When a decreases
    # by one, append a new position and increase the budget by one.
    # Multiplying by (1+d) misses precisely the old positions using
    # one more tag, with the new position ordinary.
    limit = min(n, r)
    ways = coefficient = 1
    factor = best = other**limit
    for i in range(1, limit + 1):
        coefficient = coefficient * (n - limit + i - 1) * d // i
        ways = (1 + d) * ways + coefficient
        factor = factor // other if other else int(i == limit)
        best = max(best, ways * factor)
    return best


def arbitrary(q, n, r, labels):
    """Optimize a single public function. d tags use the ordinary label."""
    if not n or not r or labels > q:
        return 1
    if labels == 1:
        return sparse(q, n, r)
    if r == 1:
        return one(q, n, labels)
    if r >= n:
        return ceiling(q + 1, labels) ** n
    # For a fixed largest other bucket, increasing d can only cost more.
    # Test d=0 and the first d at which each smaller bucket becomes possible.
    m = ceiling(q, labels - 1)
    best = m**r
    # Price is nondecreasing in each argument separately. Use the
    # least d and least other over an interval as a lower bound there.
    intervals = [(0, m - 1)]
    while intervals:
        lo, hi = intervals.pop()
        if lo > hi or price(q - (labels - 1) * hi, lo, n, r) >= best:
            continue
        mid = (lo + hi) // 2
        best = min(best, price(q - (labels - 1) * mid, mid, n, r))
        intervals.extend([(lo, mid - 1), (mid + 1, hi)])
    return best


def check_public():
    """Compute the minimum independently by partitioning every actual packet.

    Use one representative per tag and one negative infinity. The two host
    answer vectors distinguish all such packets under constant device outputs.
    No color search is needed on this family.
    """
    q, n = 4, 3
    words = range(q + 1)  # 0 stands for negative infinity.
    answers = [(0, q // 2)] + [(u, u) for u in range(q)]
    trials = 0
    for r in range(n + 1):
        packets = [
            p for p in itertools.product(words, repeat=n) if sum(x != 0 for x in p) <= r
        ]
        require(
            len({tuple(answers[x] for x in p) for p in packets}) == len(packets),
            "two host answers must separate the alphabet",
        )
        for labels in range(1, q + 2):
            best = len(packets)
            for table in itertools.product(range(labels), repeat=q + 1):
                classes = Counter(tuple(table[x] for x in p) for p in packets)
                actual = max(classes.values())
                counts = Counter(table[1:])
                d = counts.pop(table[0], 0)
                require(
                    actual == price(d, max(counts.values(), default=0), n, r),
                    f"wrong price for map {table} at budget {r}",
                )
                best = min(best, actual)
                trials += 1
            require(best == arbitrary(q, n, r, labels), "nonlinear optimum")
    return trials


def check_parities():
    """Find lower bounds from actual indistinguishable device outputs.

    For each uniform operation choose inputs in its constant-result class.
    Also check the intersection, where either operation may be selected. For
    any ordinary anchor count how many different NaN outcomes are possible.
    Independently vary a pair on the first r positions to test near-full views.
    """
    fmt = Format(2, 2, 0)
    n = 3
    found = defaultdict(list)
    rows_checked = 0
    # Projections of the two actual return tags. None means the device is
    # outside that operation's marker class.
    outputs = [(fmt.answer(x), fmt.answer(x, t4=True)) for x in range(1 << fmt.width)]
    for rows in spaces(fmt.width):
        labels = [
            tuple((row & x).bit_count() & 1 for row in rows)
            for x in range(1 << fmt.width)
        ]
        b, any_pair = 0, False
        for selection in ((0,), (1,), (0, 1)):
            normal = defaultdict(set)
            exceptional = defaultdict(set)
            for x, pair in enumerate(outputs):
                result = tuple(pair[t] for t in selection)
                if None in result:
                    continue
                sets = exceptional if x & low(fmt.width - 1) > fmt.inf else normal
                sets[labels[x]].add(result)
            for v in set(normal) | set(exceptional):
                tags = exceptional[v]
                any_pair |= len(normal[v] | tags) > 1
                for ordinary in normal[v]:
                    b = max(b, len(tags - {ordinary}))
        for r in range(n + 1):
            # Count assignments directly, without binomial coefficients.
            actual = sum(
                1
                for packet in itertools.product(range(b + 1), repeat=n)
                if packet.count(0) >= n - r
            )
            if any_pair:
                actual = max(actual, 2**r)
            expected = parity(fmt, n, r, len(rows))
            require(actual >= expected, f"missing parity witness: {rows}, r={r}")
            found[len(rows), r].append((actual, rows))
        rows_checked += 1
    for (k, r), values in found.items():
        amount = min(actual for actual, _ in values)
        require(amount == parity(fmt, n, r, k), "loose lower bound")
        if k == fmt.width - 1 and 0 < r < n:
            optimal = [rows for m, rows in values if m == amount]
            require(
                optimal == [tuple(1 << j for j in range(k))],
                "unexpected one-bit omission",
            )
    require(rows_checked == 2825, "partial parity inventory")
    return rows_checked


def rank_packet(symbols, b, r):
    """Rank with the last position outermost and the ordinary symbol first."""
    value = 0
    for i in reversed(range(len(symbols))):
        digit = symbols[i]
        if digit is not None:
            require(r and 0 <= digit < b, "invalid digit or too many NaNs")
            value += sparse(b, i, r) + digit * sparse(b, i, r - 1)
            r -= 1
    return value


def unrank_packet(value, b, n, r):
    require(0 <= value < sparse(b, n, r), "code outside alphabet")
    out = [None] * n
    for i in reversed(range(n)):
        first = sparse(b, i, r)
        if value >= first:
            out[i], value = divmod(value - first, sparse(b, i, r - 1))
            r -= 1
    return out


def tag(x):
    if x & (SIGN - 1) <= INF:
        return None
    return ((x >> 31) << 22) | (x & (QUIET - 1))


def split(x, kind, d, m):
    """Return a public byte and optional digit for a single word."""
    t = tag(x)
    if kind == "batch":
        byte = (x >> 24) ^ ((x >> 4) & 255)
        return byte, None if t is None else (t >> 12) << 4 | (t & 15)
    if kind == "low":
        return x & 255, None if t is None else t >> 8
    require(kind == "free", "unknown byte")
    if t is None or t < d:
        return 0, t
    group, digit = divmod(t - d, m)
    return group + 1, digit


def parameters(n, kind):
    if kind == "free":
        count = one(TAGS, n, 256)
        return max(0, TAGS - 255 * count), count
    return 32768, 1 + n * 32768


def send(words, kind):
    """Encode for the promise of at most one input NaN."""
    d, m = parameters(len(words), kind)
    labels, digits = zip(*(split(x, kind, d, m) for x in words), strict=True)
    present = [i for i, c in enumerate(digits) if c is not None]
    require(len(present) <= 1, "too many NaNs")
    if kind == "free" and any(labels):
        return labels, digits[present[0]]
    return labels, rank_packet(digits, d, 1)


def receive(labels, message, kind):
    d, m = parameters(len(labels), kind)
    require(all(0 <= b <= 255 for b in labels) and 0 <= message < m, "out of range")
    if kind == "free" and any(labels):
        require(sum(b != 0 for b in labels) == 1, "two occupied buckets")
        i = next(i for i, b in enumerate(labels) if b)
        answer = d + (labels[i] - 1) * m + message
        require(answer < TAGS, "unused bucket code")
        tagged = [None] * len(labels)
        tagged[i] = answer
        return tagged
    digits = unrank_packet(message, d, len(labels), 1)
    for i, item in enumerate(digits):
        if item is not None:
            if kind == "low":
                digits[i] = item << 8 | labels[i]
            elif kind == "batch":
                high = 255 if item >> 14 else 127
                digits[i] = (item >> 4) << 12 | (high ^ labels[i]) << 4 | (item & 15)
    return digits


def codecs():
    for b in (0, 1, 2, 7):
        for n in range(5):
            for r in range(n + 1):
                count = sparse(b, n, r)
                for k in range(count):
                    decoded = unrank_packet(k, b, n, r)
                    require(
                        rank_packet(decoded, b, r) == k, "ranking is not invertible"
                    )
    # Test both sides of every nonlinear bucket boundary, the two signs
    # and the two systematic bit slices, in each position in a packet.
    n = 32
    d, m = parameters(n, "free")
    edges = {
        0,
        1,
        15,
        16,
        127,
        128,
        255,
        256,
        4095,
        4096,
        QUIET - 1,
        QUIET,
        QUIET + 1,
        TAGS - 1,
    }
    for i in range(256):
        edges.update(t for t in (d + i * m - 1, d + i * m) if 0 <= t < TAGS)
    basic = [0, SIGN, 1, SIGN | 1, INF, SIGN | INF, INF - 1, SIGN | INF - 1] * 4
    checked = 0
    for name in ("batch", "low", "free"):
        require(receive(*send(basic, name), name) == [None] * n, "ordinary packet")
        for t in sorted(edges):
            payload = t & (QUIET - 1)
            for q in (0, QUIET):
                if q == 0 and not payload:
                    continue
                x = ((t >> 22) << 31) | INF | q | payload
                for i in range(n):
                    words = basic.copy()
                    words[i] = x
                    labels, code = send(words, name)
                    recovered = receive(labels, code, name)
                    require(
                        recovered[i] == t and recovered.count(None) == n - 1,
                        f"{name} lost tag {t} at position {i}",
                    )
                    checked += 1
    for bad in (
        lambda: send([0x7F800001, 0xFFC00000], "free"),
        lambda: receive([1, 2], 0, "free"),
        lambda: receive([0] * n, 1 + n * d, "free"),
        lambda: receive([0] * n, 1 + n * 32768, "low"),
        lambda: receive([0], -1, "batch"),
        lambda: rank_packet([1, 1], 2, 1),
    ):
        try:
            bad()
        except ValueError:
            continue
        raise ValueError("invalid packet accepted")
    return checked


def default_cases():
    fmt = Format(22, 8, 4)
    require(
        [parity(fmt, 32, 1, k) for k in (0, 8, 22, 23, 30, 31, 32)]
        == [268435457, 1048577, 65, 33, 33, 2, 1],
        "binary32 parity transitions",
    )
    require(
        (parity(fmt, 32, 32, 8) - 1).bit_length() == 481
        and (parity(fmt, 32, 32, 0) - 1).bit_length() == 737,
        "block width",
    )
    require(parameters(32, "free") == (893, 32893), "byte allocation")
    # Cross-check the recurrence and interval pruning with the direct
    # sum at every allocation of the ordinary bucket on small problems.
    for q in (1, 2, 4, 7, 16, 31):
        for n in range(1, 7):
            for r in range(n + 1):
                for labels in range(2, q + 3):
                    direct = min(
                        max(
                            ceiling(q - d, labels - 1) ** a * sparse(d, n - a, r - a)
                            for a in range(r + 1)
                        )
                        for d in range(q + 1)
                    )
                    require(direct == arbitrary(q, n, r, labels), "allocation search")
    cases = check_public()
    linear = check_parities()
    tested = codecs()
    print(f"NaN packet reduced views={linear} map-budget pairs={cases}")
    print(f"NaN packet position trials={tested} invalid codes rejected=6")
    print(
        f"NaN packet n=32 r=1 parity={parity(fmt, 32, 1, 8)} unrestricted={one(TAGS, 32, 256)}"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--packet",
        type=int,
        nargs=3,
        metavar=("WORDS", "NANS", "BITS"),
        help="calculate both costs for a binary32 packet",
    )
    args = parser.parse_args()
    if args.packet is None:
        default_cases()
    else:
        n, r, k = args.packet
        if not (1 <= n <= 1024 and 0 <= r <= n and 0 <= k <= 32):
            parser.error("expected 1 to 1024 words, a valid NaN count and 0 to 32 bits")
        for title, alphabet in (
            ("parity", parity(Format(22, 8, 4), n, r, k)),
            ("unrestricted", arbitrary(TAGS, n, r, 1 << k)),
        ):
            bits = (alphabet - 1).bit_length()
            count = f" symbols={alphabet}" if bits <= 4096 else ""
            print(f"{title}{count} bits={bits}")
