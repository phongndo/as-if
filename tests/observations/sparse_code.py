"""Construct a sparse packet code and check a certificate of optimality.

A public function gives one label per symbol. All ordinary symbols have
the same label. Other labels reveal an exception, but may each conceal
several tags. A single private integer indexes the remaining possibilities.
See real/AsIfReal/SparseCapacity.lean for the exact feasibility criterion.
"""

from dataclasses import dataclass
from math import comb


def sparse(b: int, n: int, r: int) -> int:
    """Packets on a distinguished symbol plus b alternatives, at most r used."""
    if r >= n:
        return (1 + b) ** n
    return sum(comb(n, j) * b**j for j in range(r + 1))


def peak(d, other, n, r):
    """Return the largest class and a number of forced positions attaining it.

    When the number of forced positions decreases by one, add a position
    and increase the budget by one. Multiplying by (1+d) misses precisely
    the old positions using one more tag, with the new position ordinary.
    """
    limit = min(n, r)
    ways = coefficient = 1
    factor = other**limit
    best = (factor, limit)
    for i in range(1, limit + 1):
        coefficient = coefficient * (n - limit + i - 1) * d // i
        ways = (1 + d) * ways + coefficient
        factor = factor // other if other else int(i == limit)
        best = max(best, (ways * factor, limit - i))
    return best


@dataclass(frozen=True)
class Choice:
    # At most d tags can share the public label of the ordinary symbol.
    d: int
    other: int
    states: int


@dataclass(frozen=True, order=True)
class Interval:
    """All choices of 'other' in [lo,hi] require at least 'states' messages."""

    lo: int
    hi: int
    forced: int


def ceiling(a, b):
    return (a + b - 1) // b


def solve(q, n, r, labels):
    """Minimize the price. Account for all choices between tested endpoints.

    At fixed a, b**a * sparse(q-p*b, n-a, r-a) has no interior minimum
    below both endpoints. This is proved in SparseIntervals.lean. The
    maximizing a may change between endpoints. Split when necessary.
    """
    if q < 1 or n < 0 or r < 0 or labels < 1:
        raise ValueError("invalid coding problem")
    if labels == 1:
        return Choice(q, 0, sparse(q, n, r)), []
    p = labels - 1
    # Once all tags fit outside the ordinary label, increasing the
    # largest other bucket cannot help. This also proves the tail bound.
    high = ceiling(q, p)
    best = Choice(0, high, high ** min(n, r))

    def visit(b):
        nonlocal best
        d = q - p * b
        states, a = peak(d, b, n, r)
        if states < best.states:
            best = Choice(d, b, states)
        return a

    certificate = []

    def cover(lo, hi, left, right):
        if left == right:
            if certificate and certificate[-1].forced == left:
                lo = certificate.pop().lo
            certificate.append(Interval(lo, hi, left))
            return
        mid = (lo + hi) // 2
        cover(lo, mid, left, left if mid == lo else visit(mid))
        cover(mid + 1, hi, right if mid + 1 == hi else visit(mid + 1), right)

    cover(0, high - 1, visit(0), visit(high - 1))
    return best, certificate


def verify(q, n, r, labels, solution, certificate):
    """Check both bounds directly. Does not call the search or its recurrence."""
    if any(
        type(x) is not int
        for x in (q, n, r, labels, solution.d, solution.other, solution.states)
    ):
        raise ValueError("integer parameters required")
    p = labels - 1
    t = min(n, r)
    if (
        q < 1
        or p < 0
        or t < 0
        or min(solution.d, solution.other) < 0
        or solution.d + p * solution.other < q
    ):
        raise ValueError("insufficient tag capacity")
    # Even for one public label, certify the submitted capacities for
    # every a in Fits. Otherwise an inconsistent unused bucket can pass.
    for a in range(t + 1):
        if solution.other**a * sparse(solution.d, n - a, r - a) > solution.states:
            raise ValueError("undersized private alphabet")
    if not p:
        if certificate or solution.states != sparse(q, n, r):
            raise ValueError("single label")
        return
    # From b=ceil(q/p) upward the fully forced vector already suffices.
    end = ceiling(q, p)
    if end**t < solution.states:
        raise ValueError("missing tail bound")
    start = 0
    for step in certificate:
        lo, hi, a = step.lo, step.hi, step.forced
        if (
            any(type(x) is not int for x in (lo, hi, a))
            or lo != start
            or not lo <= hi < end
            or not 0 <= a <= t
        ):
            raise ValueError("invalid certificate interval")
        for b in (lo, hi):
            if b**a * sparse(q - p * b, n - a, r - a) < solution.states:
                raise ValueError("weak interval witness")
        start = hi + 1
    if start != end:
        raise ValueError("incomplete certificate")


def rank_packet(symbols, b, r):
    """Rank with the last position outermost and the ordinary symbol first."""
    value = 0
    for i in reversed(range(len(symbols))):
        digit = symbols[i]
        if digit is not None:
            if not r or not 0 <= digit < b:
                raise ValueError("invalid digit or too many exceptions")
            value += sparse(b, i, r) + digit * sparse(b, i, r - 1)
            r -= 1
    return value


def unrank_packet(value, b, n, r):
    if not 0 <= value < sparse(b, n, r):
        raise ValueError("code outside alphabet")
    out = [None] * n
    for i in reversed(range(n)):
        first = sparse(b, i, r)
        if value >= first:
            out[i], value = divmod(value - first, sparse(b, i, r - 1))
            r -= 1
    return out


def encode(tags, q, r, plan):
    """Use consecutive tags per public bucket, then rank in mixed radix."""
    labels = []
    hidden = []
    value = 0
    radix = 1
    for tag in tags:
        if tag is not None and not 0 <= tag < q:
            raise ValueError("tag out of range")
        if tag is None or tag < plan.d:
            hidden.append(tag)
            labels.append(0)
        else:
            if not r or not plan.other:
                raise ValueError("too many forced positions")
            group, digit = divmod(tag - plan.d, plan.other)
            labels.append(1 + group)
            value += radix * digit
            radix *= plan.other
            r -= 1
    return labels, value + radix * rank_packet(hidden, plan.d, r)


def decode(labels, message, q, r, plan):
    if not 0 <= message < plan.states:
        raise ValueError("message out of range")
    tags = []
    for label in labels:
        if not label:
            tags.append(None)
            continue
        if label < 0 or not r or not plan.other:
            raise ValueError("impossible public labels")
        message, digit = divmod(message, plan.other)
        tag = plan.d + (label - 1) * plan.other + digit
        if tag >= q:
            raise ValueError("unused bucket code")
        tags.append(tag)
        r -= 1
    hidden = iter(unrank_packet(message, plan.d, tags.count(None), r))
    return [next(hidden) if t is None else t for t in tags]
