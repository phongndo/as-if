"""Price a shared word-recovery message when only a few inputs may be NaNs.

The hardware experiments establish individual word relations for particular
builds. This calculation assumes their coordinatewise application. It neither
runs a GPU nor assumes that a packet can switch devices between positions.
"""

import argparse
import itertools
from collections import Counter, defaultdict
from dataclasses import replace

import block_message
import public_fields
from nan_message import Format, low, require, spaces
from sparse_code import (
    Choice,
    Interval,
    ceiling,
    decode,
    encode,
    peak,
    rank_packet,
    solve,
    sparse,
    unrank_packet,
    verify,
)

TAGS = 1 << 23
SIGN = 1 << 31
INF = 0x7F800000
QUIET = 0x400000


def parity(bits, n, r, k):
    if k >= bits.width:
        return 1
    if k == bits.width - 1:
        return 2 ** min(n, r)
    return sparse(1 << max(0, bits.payload + 1 - k), n, r)


def one(q, n, labels):
    """Smallest m with q <= (labels-1)m + floor((m-1)/n)."""
    return ceiling(1 + n * q, 1 + n * (labels - 1))


def arbitrary(q, n, r, labels):
    plan, cert = solve(q, n, r, labels)
    verify(q, n, r, labels, plan, cert)
    return plan.states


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
                    actual == peak(d, max(counts.values(), default=0), n, r)[0],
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


def five_packets():
    """Each probe alone merges the ordinary symbol with a different tag."""
    fmt = Format(22, 8, 4)
    e = SIGN | INF
    packets = [(e, e)]
    for x in (INF | QUIET, e | QUIET):
        packets.extend(((x, e), (e, x)))
    require(all((x & 255) == 0 for p in packets for x in p), "public labels")
    answers = [
        tuple(tuple(fmt.answer(x, t4=t4) for x in p) for t4 in (False, True))
        for p in packets
    ]
    sizes = [len({row[i] for row in answers}) for i in range(2)]
    require(sizes == [3, 3] and len(set(answers)) == 5, "collapsed joint answer")
    require(len({send(p, "low")[1] for p in packets}) == 5, "shared encoder")


def allocations():
    checks = 0
    # Exhaust all tag patterns in this small alphabet, including the
    # promises r=0 and r=n, independent of the search recurrence.
    for q in (1, 2, 4):
        for n in range(5):
            for r in range(n + 1):
                for labels in range(1, q + 3):
                    plan, cert = solve(q, n, r, labels)
                    verify(q, n, r, labels, plan, cert)
                    distinct = set()
                    for tags in itertools.product([None, *range(q)], repeat=n):
                        if n - tags.count(None) > r:
                            continue
                        public, m = encode(tags, q, r, plan)
                        require(
                            all(0 <= label < labels for label in public), "label cost"
                        )
                        require((tuple(public), m) not in distinct, "reused encoding")
                        distinct.add((tuple(public), m))
                        require(
                            decode(public, m, q, r, plan) == list(tags),
                            "allocation round trip",
                        )
                        checks += 1
    # One small change to either half of a certificate must fail.
    plan, cert = solve(TAGS, 32, 1, 256)
    require(
        (plan.d, plan.other, plan.states) == (893, 32893, 32893),
        "wrong one-NaN allocation",
    )
    weak = Interval(0, cert[-1].hi, 0)
    controls = [
        ((TAGS, 32, 1, 256), damaged, intervals)
        for damaged, intervals in (
            (replace(plan, d=plan.d - 1), cert),
            (replace(plan, states=plan.states - 1), cert),
            (replace(plan, states=plan.states + 1), cert),
            (plan, cert[1:]),
            (plan, cert + cert[-1:]),
            (plan, [weak]),
        )
    ]
    controls.append(((1, 1, 1, 1), Choice(1, 100, 2), []))
    # The larger of 6-b and b attains 6 and 4 at opposite ends, but 3
    # inside. Neither choice of forced count covers this whole interval.
    for a in (0, 1):
        controls.append(((5, 1, 1, 2), Choice(2, 3, 4), [Interval(0, 4, a)]))
    # Here a=1 is worse than both a=0 and a=2. Check all three.
    middle, parts = solve(TAGS, 10, 2, 8)
    require(middle == Choice(131072, 1179648, 1391570583552), "wrong middle peak")
    controls.append(((TAGS, 10, 2, 8), replace(middle, states=middle.other**2), parts))
    for problem, damaged, intervals in controls:
        try:
            verify(*problem, damaged, intervals)
        except ValueError:
            continue
        raise ValueError("invalid certificate accepted")
    # The one-exception formula cannot simply be raised to a power.
    require(arbitrary(TAGS, 32, 8, 256) == 32892**8 < 32893**8, "budget tradeoff")
    for k in range(12, 24):
        for r in (0, 1, 5, 31, 32):
            require(
                arbitrary(TAGS, 32, r, 1 << k) == (1 + (TAGS >> k)) ** r,
                "wide public labels",
            )
    return checks, len(controls)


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
    five_packets()
    count, rejected = allocations()
    print(
        f"NaN packet joint=3,3,5 general round trips={count} rejected certificates={rejected}"
    )
    packets, headers = block_message.self_test()
    print(f"NaN packet block round trips={packets} escape headers={headers}")
    programs, rounds = public_fields.self_test()
    print(f"NaN packet causal strategies={programs} round trips={rounds}")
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
    parser.add_argument(
        "--marked",
        type=int,
        metavar="TAGS",
        help="compare public-field deadlines with this many NaNs and a known mask",
    )
    parser.add_argument(
        "--explain",
        action="store_true",
        help="show the lower-bound intervals for --packet",
    )
    args = parser.parse_args()
    if args.explain and not args.packet:
        parser.error("--explain requires --packet")
    if args.marked is not None:
        if args.packet or not 1 <= args.marked <= 1024:
            parser.error("--marked takes a count from 1 to 1024 without --packet")
        for name, states in public_fields.prices(args.marked).items():
            print(f"{name} symbols={states} bits={(states - 1).bit_length()}")
    elif args.packet is None:
        default_cases()
    else:
        n, r, k = args.packet
        if not (1 <= n <= 1024 and 0 <= r <= n and 0 <= k <= 32):
            parser.error("expected 1 to 1024 words, a valid NaN count and 0 to 32 bits")
        plan, certificate = solve(TAGS, n, r, 1 << k)
        verify(TAGS, n, r, 1 << k, plan, certificate)
        for title, alphabet in (
            ("parity", parity(Format(22, 8, 4), n, r, k)),
            ("unrestricted", plan.states),
        ):
            bits = (alphabet - 1).bit_length()
            count = f" symbols={alphabet}" if bits <= 4096 else ""
            print(f"{title}{count} bits={bits}")
        print(f"tags on ordinary label={plan.d} largest other bucket={plan.other}")
        if args.explain:
            for step in certificate:
                print(f"b={step.lo}..{step.hi} forced={step.forced}")
            if k:
                print(f"b>={ceiling(TAGS, (1 << k) - 1)} forced={r}")
