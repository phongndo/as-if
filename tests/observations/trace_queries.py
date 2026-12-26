"""Reconstruct certificates, complete query orders and charges for each mixture."""

from itertools import combinations_with_replacement

from tests.inference.head_queries import instance_paths, partition, paths
from tests.inference.head_resume import resume_paths
from tests.observations.trace import expect


def minimum(lo, x, hi, w):
    """Compare a certificate that probes w with one that defends its floor."""
    rivals = [j for j in range(len(x)) if j != w]

    def threats(floor):
        return [j for j in rivals if (hi[j], -j) > (floor, -w)]

    probed = [w, *threats(x[w])]
    if any((x[j], -j) > (lo[w], -w) for j in rivals):
        return probed
    return min(probed, threats(lo[w]), key=len)


def weighted(lines, lo, scores, hi, j, prices, maxima=None):
    """Use final ranks to recover the traces, including zero-mass starts."""
    n = len(scores)
    h, above, middle = partition(lo, hi)
    w = scores.index(max(scores))
    uppers = sorted(range(n), key=lambda i: (-hi[i], i))
    score = tuple(i for i in uppers if lo[i] < hi[i] and (hi[i], -i) >= (scores[w], -w))

    def route(rows):
        for count, i in enumerate(rows, 1):
            if (scores[i], -i) > (lo[h], -h):
                prefix = rows[:count]
                return prefix + tuple(r for r in score if r not in prefix)
        return rows

    series = "weighted" if maxima is None else "price-range"
    highest = maxima if maxima is not None else prices

    def price(path):
        return sum((prices[i] + highest[i]) // 2 for i in path)

    p, c = sum(prices[i] for i in above), highest[h]
    low_k = p + sum(prices[i] for i in middle)
    high_k = p + prices[h]
    total = sum(highest[i] for i in middle)
    ways = []
    if not total:
        ways.append((1, 1, route(above + middle)))
    elif not c:
        ways.append((1, 1, score))
    else:

        def ticket(k):
            return 1 if k < 3 else 4

        triangle = (total**2 + sum(highest[i] ** 2 for i in middle)) // 2
        risk = max(triangle, total * (total - prices[h]))
        ways.append((risk * low_k, risk * ticket(low_k), score))
        for k, i in enumerate(middle):
            path = route(above + middle[k:] + middle[:k])
            ways.append(
                (c * highest[i] * high_k, c * highest[i] * ticket(high_k), path)
            )
    mass = sum(a for a, _, _ in ways)
    spent = sum(a * price(path) for a, _, path in ways)
    fields = [v for a, _, path in ways for v in (a, w, len(path), *path)]
    expect(lines, series, n, j, mass, spent, *fields, *(step for _, step, _ in ways))


def queries(lines):
    triples = list(combinations_with_replacement((-1, 0, 1), 3))
    for n in range(1, 6):
        for j in range(10**n):
            l, x, u = zip(*(triples[j // 10**i % 10] for i in range(n)))
            m, score, forward, reverse = paths(l, u, x)
            w = x.index(max(x))
            cert = minimum(l, x, u, w)
            records = []
            d = max(2 * (m - 1), m + 1)
            work = 0
            if m:
                for weight, (winner, path) in [
                    (m * d, score),
                    (1, forward),
                    (1, reverse),
                ]:
                    if winner != w:
                        raise ValueError(f"wrong winner on {n}, {j}")
                    work += weight * len(path)
                    records.extend([weight, winner, len(path), *path])
            else:
                records = [2, w, 0]
            if work > (m * d + 2 + d) * len(cert):
                raise ValueError(f"cost exceeds bound on {n}, {j}")
            p, q, a, left, right = instance_paths(l, u, x)
            if p + q != m or a != score:
                raise ValueError(f"inconsistent partition on {n}, {j}")
            records.extend([p, q])
            d = max(2 * (q - 1), q + 1) if q else 0
            survey = p + 1 if q else 1
            work = 0
            for weight, (winner, path) in [(m * d, a), (survey, left), (survey, right)]:
                if winner != w:
                    raise ValueError(f"wrong fixed-box winner on {n}, {j}")
                work += weight * len(path)
                records.extend([weight, winner, len(path), *path])
            if work > (m * d + 2 * survey + d) * len(cert):
                raise ValueError(f"cost exceeds fixed-box bound on {n}, {j}")
            y = 4 if q and p + 1 >= 3 else 1
            records.extend([d * (4 if m >= 3 else 1), y, y])
            pp, qq, *resumed = resume_paths(l, u, x)
            if (pp, qq) != (p, q):
                raise ValueError(f"inconsistent resumed partition on {n}, {j}")
            for weight, old, (winner, path) in zip(
                (m * d, survey, survey), (a, left, right), resumed, strict=True
            ):
                if winner != w or not len(cert) <= len(path) <= len(old[1]):
                    raise ValueError(f"inconsistent resumed search on {n}, {j}")
                records.extend([weight, winner, len(path), *path])
            expect(lines, "query", n, j, w, len(cert), *cert, m, *records)
            if n <= 4:
                weighted(lines, l, x, u, j, (3, 8, 1, 2))
                floors = [(j + i) % 3 for i in range(n)]
                caps = [v + (j + 2 * i) % 4 for i, v in enumerate(floors)]
                weighted(lines, l, x, u, j, floors)
                weighted(lines, l, x, u, j, floors, caps)
    for j in range(32):
        scores = tuple(j >> i & 1 for i in range(5))
        weighted(lines, (0,) * 5, scores, (1,) * 5, j, (14, 1, 2, 3, 8))
