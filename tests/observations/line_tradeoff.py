"""Exact recovery of a fixed positive partition from shifted row copies.

An image labels every input row and reveals every output label. A pulse
reveals just one cut bit. Terminal information can depend arbitrarily on
the partition, but no query can depend on that information. No timing,
scratch contents or other state passes between copies.

Check 1..7 rows, 1..3 labels, 0..3 images and 0..n-1 pulse and
terminal-bit budgets. Count fixed sets and answer classes per depth.
"""

from functools import cache
from itertools import product


def shifted(image, cuts):
    """Bit j of cuts ends a turn immediately after input row j."""
    rows = [*image, -1]
    start = 0
    for end in range(1, len(rows)):
        if end == len(image) or cuts & (1 << (end - 1)):
            # Write backwards to preserve the snapshot within this turn.
            # The next turn reads the updated first row.
            for j in range(end - 1, start - 1, -1):
                rows[j + 1] = rows[j]
            start = end
    return tuple(rows[1:])


def classes(answers):
    """Represent each answer class by the bitset of its possible schedules."""
    groups = {}
    for i, answer in enumerate(answers):
        groups[answer] = groups.get(answer, 0) | (1 << i)
    return groups


def blocks(answers):
    return tuple(sorted(classes(answers).values()))


def minimax(images, pulses):
    """Smallest worst-case number of schedules left before terminal advice."""

    @cache
    def choices(state, image):
        # Only the split of this particular residual family matters.
        # Repeating a query, or making any other constant query, cannot help.
        splits = set()
        for query in images if image else pulses:
            children = tuple(sorted(s for x in query if (s := x & state)))
            if len(children) > 1:
                splits.add(children)
        return sorted(splits, key=len, reverse=True)

    @cache
    def solve(state, d, p):
        best = state.bit_count()
        if best <= 1:
            return best
        # Allow either kind of next probe. Each answer branch then chooses
        # its own continuation, using only its remaining budgets.
        for image in (True, False):
            if not (d if image else p):
                continue
            a, b = (d - 1, p) if image else (d, p - 1)
            for split in choices(state, image):
                worst = max(solve(child, a, b) for child in split)
                best = min(best, worst)
                if best == 1:
                    return best
        return best

    return solve


def independent(state):
    """All combinations of the varying boundary flags occur."""
    if not state:
        return False
    first = (state & -state).bit_length() - 1
    left = state
    vary = 0
    while left:
        bit = left & -left
        vary |= first ^ (bit.bit_length() - 1)
        left -= bit
    return state.bit_count() == 1 << vary.bit_count()


def queries(n, m):
    # Every subset of the n-1 internal edges describes one positive partition.
    schedules = range(1 << (n - 1))
    images = {
        blocks(shifted(x, s) for s in schedules) for x in product(range(m), repeat=n)
    }
    pulses = [blocks(s & (1 << j) for s in schedules) for j in range(n - 1)]
    if not all(independent(group) for q in (*images, *pulses) for group in q):
        raise ValueError(f"dependent flags after a single query for {n=} {m=}")
    return schedules, images, pulses


def residual(solve, n, m, d, mask, answer, child):
    """Stronger prediction for a family with some boundary flags specified.

    A known cut forwards the previous output. A known noncut starts a
    separate segment with an independent first label. Count unknown edges
    per segment, then test every remaining pulse budget. The search above
    uses neither this segmentation nor the predicted ambiguity.
    """
    edges = [0]
    for j in range(n - 1):
        if not mask & (1 << j):
            edges[-1] += 1
        elif not answer & (1 << j):
            edges.append(0)
    hidden = sum(k // m**d for k in edges)
    budgets = 1 + sum(edges)
    for p in range(budgets):
        left = solve(child, d, p)
        if left != 1 << max(0, hidden - p):
            raise ValueError(f"residual {n=} {m=} {d=} {mask=} {answer=} {p=} {left=}")
    return budgets


def check(n, m):
    schedules, images, pulses = queries(n, m)
    solve = minimax(images, pulses)
    root = (1 << len(schedules)) - 1
    adaptive = fixed = families = residuals = 0
    for d in range(4):
        for p in range(n):
            left = solve(root, d, p)
            # The terminal word can label candidates separately in every
            # leaf. Those leaves are disjoint even if the word is precomputed.
            for b in range(n):
                if (left <= 1 << b) != (n <= m**d * (1 + p + b)):
                    raise ValueError(f"adaptive {n=} {m=} {d=} {p=} {b=} {left=}")
                adaptive += 1

        # A prescribed set of pulse positions can be exposed up front.
        # This simulates every interleaving by saving the bits for later.
        # Test the exact leaf size for every set, including nonconsecutive
        # and interior positions. This checks all terminal budgets at once.
        for mask in schedules:
            p = mask.bit_count()
            answers = classes(s & mask for s in schedules)
            left = max(solve(child, d, 0) for child in answers.values())
            if left != 1 << ((n - 1 - p) // m**d):
                raise ValueError(f"fixed {n=} {m=} {d=} {mask=} {left=}")
            fixed += 1
            families += len(answers)
            for bits, child in answers.items():
                residuals += residual(solve, n, m, d, mask, bits, child)
    if (n, m) == (7, 3):
        chronology(schedules, solve(root, 1, 0))
    return adaptive, fixed, families, residuals


def chronology(schedules, worst):
    # One terminal bit cannot split four schedules. If the same budget
    # selects the probe in advance, the bit and response identify all 64.
    if worst != 4:
        raise ValueError("unexpected one-image ternary ambiguity")
    probes = ((0, 1, 2, 0, 1, 2, 0), (0, 1, 2, 1, 2, 1, 2))
    # Bit s selects the probe for schedule s. Keep one schedule for each
    # first-probe answer and send the remaining 20 to the second probe.
    mask = 0xC808B0C087C0B0C0
    for bit, probe in enumerate(probes):
        answers = [shifted(probe, s) for s in schedules if (mask >> s) & 1 == bit]
        if len(set(answers)) != (44, 20)[bit]:
            raise ValueError("collision with early advice")


def controls():
    # Four rows separate adaptive and predetermined pulse positions.
    # The alternating probe leaves either cut 2 or cut 3 unknown.
    schedules, images, pulses = queries(4, 2)
    root = (1 << len(schedules)) - 1
    alternating = blocks(shifted((0, 1, 0, 1), s) for s in schedules)
    if minimax([alternating], pulses)(root, 1, 1) != 1:
        raise ValueError("missed the branch-dependent pulse")
    solve = minimax(images, pulses)
    if any(max(solve(child, 1, 0) for child in q) == 1 for q in pulses):
        raise ValueError("a predetermined pulse matched adaptive probing")
    if minimax(images, pulses[:2])(root, 1, 1) != 2:
        raise ValueError("one pulse was allowed to read a two-position menu")
    if independent((1 << 0) | (1 << 3)):
        raise ValueError("parity was mistaken for independent decisions")

    # A known answer can change the cost of identifying all remaining
    # decisions. A cut before row two joins the two unknowns into
    # one segment. A fresh row two separates them.
    known = classes(s & 2 for s in schedules)
    if (solve(known[2], 1, 0), solve(known[0], 1, 0)) != (2, 1):
        raise ValueError("missed the benefit of a fresh anchor")

    # A read-only input would erase schedule information. Leaking the
    # cut mask as part of the output would instead allow one-shot recovery.
    invisible, leaked = blocks(0 for _ in schedules), blocks(schedules)
    if minimax([invisible], pulses)(root, 2, 1) != 4:
        raise ValueError("unobservable images reduced the ambiguity")
    if solve(root, 1, 0) != 2 or minimax([leaked], pulses)(root, 1, 0) != 1:
        raise ValueError("undetected schedule leak")

    # Counting two terminal bits as a factor of four in recoverable
    # length predicts success at seven rows. The best leaf bound is eight.
    schedules, images, pulses = queries(7, 2)
    if minimax(images, pulses)((1 << len(schedules)) - 1, 1, 0) != 8:
        raise ValueError("wrong terminal capacity counterexample")


def main():
    totals = [check(n, m) for m in range(1, 4) for n in range(1, 8)]
    adaptive, fixed, families, residuals = map(sum, zip(*totals, strict=True))
    if (adaptive, fixed, families, residuals) != (1680, 1524, 13116, 37176):
        raise ValueError("incomplete tradeoff domain")
    controls()
    print(
        f"Line tradeoff passed {adaptive} adaptive budgets, {fixed} fixed sets "
        f"and {residuals} residual budgets on {families} answer classes, early advice 44+20"
    )


if __name__ == "__main__":
    main()
