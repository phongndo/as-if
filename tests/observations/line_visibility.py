"""Finite checks of LineVisibility and LineSnapshot, independent of Lean.

Addresses name storage cells. A probe marks one source and asks whether its
output row is all background. All partitions of the same ordered rows are
allowed. The cost model charges for one such Boolean observation. Multiple
marks and observations of the whole image lie outside this model.
"""

from collections.abc import Callable
from dataclasses import dataclass
from itertools import (
    batched,
    combinations,
    combinations_with_replacement,
    pairwise,
    permutations,
    product,
)

type Row = tuple[int, ...]
type Points = frozenset[int]
type Probes = tuple[Points, ...]


def subsets(xs):
    for k in range(len(xs) + 1):
        yield from map(frozenset, combinations(xs, k))


def counts(n, cuts):
    return tuple(b - a for a, b in pairwise((0, *sorted(cuts), n))) if n else ()


@dataclass(frozen=True)
class Layout:
    src: tuple[Row, ...]
    dst: tuple[Row, ...]

    def probes(self) -> Probes:
        """Cut c separates the writer i and reader j precisely at i < c <= j."""
        writers = {}
        for i, row in enumerate(self.dst):
            for address in row:
                if address in writers:
                    raise ValueError("repeated destination")
                writers[address] = i
        return tuple(
            frozenset(range(writers.get(address, j) + 1, j + 1))
            for j, row in enumerate(self.src)
            for address in row
        )

    def trace(self, schedule):
        """Observe writes directly, with no interval or cut arithmetic."""
        done = set()
        visible = []
        start = 0
        for n in schedule:
            stop = start + n
            visible.extend(a in done for row in self.src[start:stop] for a in row)
            for row in self.dst[start:stop]:
                done.update(row)
            start = stop
        return tuple(visible)

    def buffered(self, schedule, f: Callable[[Row], Row], initial):
        """Read an entire turn before writing any of it."""
        memory = list(initial)
        start = 0
        for n in schedule:
            stop = start + n
            output = [f(tuple(memory[a] for a in row)) for row in self.src[start:stop]]
            for row, values in zip(self.dst[start:stop], output, strict=True):
                for a, v in zip(row, values, strict=True):
                    memory[a] = v
            start = stop
        return tuple(memory)


def operations(width):
    """Every function from w bits to w bits."""
    words = tuple(product(range(2), repeat=width))
    for outputs in product(words, repeat=len(words)):
        yield dict(zip(words, outputs, strict=True)).__getitem__


def nonlinear(x):
    # OR and AND. Both unit inputs map to (1, 0) but (1, 1) maps to itself.
    return max(x), min(x)


def finite_layout(layout, states, width, functions):
    trials = pulses = 0
    src, dst = layout.src, layout.dst
    sources = [a for row in src for a in row]
    independent = len(set(sources)) == len(sources)
    outside = set(range(len(states[0]))) - {a for row in dst for a in row}
    probes = layout.probes()
    schedules = []
    for cuts in subsets(range(1, len(src))):
        schedule = counts(len(src), cuts)
        bits = layout.trace(schedule)
        if bits != tuple(not q.isdisjoint(cuts) for q in probes):
            raise ValueError(f"intervals disagree with write trace on {layout}, {cuts}")
        schedules.append((schedule, bits))

    zero = (0,) * width
    units = [tuple(int(i == k) for i in range(width)) for k in range(width)]
    marks = [tuple(int(i == a) for i in range(len(states[0]))) for a in sources]
    for f in functions:
        sensitive = f(zero) == zero and all(f(unit) != zero for unit in units)
        by_bits, by_store = {}, {}
        for schedule, bits in schedules:
            # Independent check of Snapshot.equation against actual final storage.
            table = {}
            read = tuple(batched(bits, width))
            for initial in states:
                final = layout.buffered(schedule, f, initial)
                if any(final[a] != initial[a] for a in outside):
                    raise ValueError("outside storage changed")
                for row, dest, flags in zip(src, dst, read, strict=True):
                    x = tuple(
                        (final if seen else initial)[a] for a, seen in zip(row, flags)
                    )
                    if f(x) != tuple(final[a] for a in dest):
                        raise ValueError(
                            f"wrong visible source on {layout}, {schedule}"
                        )
                table[initial] = final
            trials += len(table)
            # Compare entire truth tables, never only a digest or the marked rows.
            signature = tuple(table.values())
            if by_bits.setdefault(bits, signature) != signature:
                raise ValueError("equal visibility with different final storage")
            if independent and sensitive:
                if by_store.setdefault(signature, bits) != bits:
                    raise ValueError("different visibility with equivalent stores")
                for index, mark in enumerate(marks):
                    observed = all(table[mark][a] == 0 for a in dst[index // width])
                    if observed != bits[index]:
                        raise ValueError(
                            f"wrong impulse on {layout}, {schedule}, {index}"
                        )
                    pulses += 1
    return trials, pulses


def storage_audit():
    layouts = trials = pulses = 0
    # At width one, allow arbitrary repeated reads and one extra storage cell.
    # At width two use all permutations of the destination storage. Three
    # rows allow an earlier write to feed another write used by a later row.
    for n, w, cells in [(n, 1, n + 1) for n in range(4)] + [(2, 2, 4), (3, 2, 6)]:
        dst = tuple(batched(range(n * w), w))
        states = tuple(product(range(2), repeat=cells))
        functions = (nonlinear,) if (n, w) == (3, 2) else tuple(operations(w))
        reads = (
            product(range(cells), repeat=n) if w == 1 else permutations(range(cells))
        )
        for addresses in reads:
            layout = Layout(tuple(batched(addresses, w)), dst)
            t, p = finite_layout(layout, states, w, functions)
            layouts += 1
            trials += t
            pulses += p
    if (layouts, trials, pulses) != (820, 397928, 24506):
        raise ValueError(f"incomplete storage domain {layouts}, {trials}, {pulses}")
    return layouts, trials, pulses


@dataclass(frozen=True)
class Plan:
    invisible: tuple[int, ...]
    visible: tuple[int, ...]
    cuts: Points


def minimize(probes: Probes, target: Points) -> Plan:
    """Minimize retained probes and, separately, cuts of an equivalent schedule."""
    hidden = []
    forbidden = set()
    for i, span in enumerate(probes):
        if span and len(span) != max(span) - min(span) + 1:
            raise ValueError("noninterval probe")
        if span.isdisjoint(target):
            hidden.append(i)
            forbidden.update(span)

    # Cover all excluded cut positions using only negative answers.
    left = forbidden.copy()
    cover = []
    while left:
        x = min(left)
        i = max((i for i in hidden if x in probes[i]), key=lambda i: max(probes[i]))
        cover.append(i)
        left.difference_update(probes[i])

    # Equal remainders need only one representative. A hit of a strict
    # subset implies a hit of the superset.
    representatives = {}
    for i, span in enumerate(probes):
        rest = span - forbidden
        if rest:
            representatives.setdefault(rest, i)
    positive = tuple(
        i
        for rest, i in representatives.items()
        if not any(s < rest for s in representatives)
    )

    # Deleting forbidden points can leave holes. Each remaining interval
    # is consecutive in the order on permitted positions.
    cuts = set()
    for rest in sorted(representatives, key=max):
        if cuts.isdisjoint(rest):
            cuts.add(max(rest))
    return Plan(tuple(cover), positive, frozenset(cuts))


def truth(probes, positions):
    """All candidate schedules, including gratuitous and forbidden cuts."""
    return {
        cuts: frozenset(
            i for i, span in enumerate(probes) if any(c in span for c in cuts)
        )
        for cuts in subsets(positions)
    }


def check_plan(probes, table, target, plan):
    """Enumerate tested subsets without assuming any decomposition is optimal."""
    yes = table[target]
    tests = plan.visible + plan.invisible
    selected = set(tests)
    if (
        len(selected) != len(tests)
        or not selected <= set(range(len(probes)))
        or not set(plan.visible) <= yes
        or not yes.isdisjoint(plan.invisible)
    ):
        raise ValueError("invalid probe selection")
    # Check the negative part independently as a minimum set cover.
    hidden = set(range(len(probes))) - yes
    blocked = set().union(*(probes[i] for i in hidden))
    if set().union(*(probes[i] for i in plan.invisible)) != blocked:
        raise ValueError("incomplete forbidden cover")
    for k in range(len(plan.invisible)):
        if any(
            set().union(*(probes[i] for i in q)) == blocked
            for q in combinations(hidden, k)
        ):
            raise ValueError("nonminimal forbidden cover")

    # A valid certificate must distinguish this target from every rival
    # answer vector. This compares every cheaper subset against all rivals.
    rivals = {yes ^ bits for bits in table.values() if bits != yes}
    if any(selected.isdisjoint(diff) for diff in rivals):
        raise ValueError("missed rival schedule")
    for k in range(len(tests)):
        if any(
            all(not diff.isdisjoint(q) for diff in rivals)
            for q in combinations(range(len(probes)), k)
        ):
            raise ValueError("nonminimal probe certificate")

    if table.get(plan.cuts) != yes:
        raise ValueError("wrong replacement schedule")
    if any(len(cuts) < len(plan.cuts) and bits == yes for cuts, bits in table.items()):
        raise ValueError("nonminimal replacement schedule")


def realize(n, probes, table):
    """Embed each interval in its own column. All filler reads are disjoint."""
    width = len(probes) or 1
    cells = n * width
    src = list(range(cells, 2 * cells))
    reader = {}
    for k, span in enumerate(probes):
        if span:
            reader[k] = max(span) * width + k
            src[reader[k]] = (min(span) - 1) * width + k
    layout = Layout(tuple(batched(src, width)), tuple(batched(range(cells), width)))
    recovered = {i: span for i, span in enumerate(layout.probes()) if span}
    expected = {i: probes[k] for k, i in reader.items()}
    if recovered != expected:
        first = min(
            i
            for i in recovered.keys() | expected.keys()
            if recovered.get(i) != expected.get(i)
        )
        raise ValueError(
            f"embedded interval at cell {first}: got {sorted(recovered.get(first, ()))} "
            f"expected {sorted(expected.get(first, ()))}"
        )
    for cuts, yes in table.items():
        seen = layout.trace(counts(n, cuts))
        if {i for i, b in enumerate(seen) if b} != {reader[k] for k in yes}:
            raise ValueError("abstract interval disagrees with realized writes")


def interval_audit():
    """All multisets through four probes on up to four interior positions."""
    families = targets = 0
    for m in range(5):
        positions = range(1, m + 1)
        intervals = [frozenset()]
        intervals.extend(
            frozenset(range(a, b + 1)) for a in positions for b in range(a, m + 1)
        )
        for size in range(5):
            for probes in combinations_with_replacement(intervals, size):
                families += 1
                table = truth(probes, positions)
                realize(m + 1, probes, table)
                for target in table:
                    result = minimize(probes, target)
                    try:
                        check_plan(probes, table, target, result)
                    except ValueError as e:
                        raise ValueError(f"{e} on {probes}, {target}, {result}") from e
                    targets += 1
    if (families, targets) != (1785, 24795):
        raise ValueError(f"incomplete interval domain {families}, {targets}")
    return families, targets


def counterexamples():
    merged, split = (2,), (1, 1)

    def identity(x):
        return x

    # A repeated input lets an earlier identity copy preserve the mark.
    d = Layout(((0,), (0,)), ((0,), (1,)))
    if d.trace(merged) == d.trace(split) or any(
        d.buffered(merged, identity, s) != d.buffered(split, identity, s)
        for s in product(range(2), repeat=2)
    ):
        raise ValueError("lost repeated-source counterexample")

    # Rows 0 and 2 write the same slot. They agree if read in the same
    # turn, but row 1 can change their shared source between those turns.
    # Row 3 sees a prior write in both schedules, from different writers.
    d = Layout(((0,), (1,), (0,), (2,)), ((2,), (0,), (2,), (3,)))
    a, b = (1, 1, 2), (1, 1, 1, 1)
    if d.trace(a) != d.trace(b) or [
        d.buffered(ns, identity, (0, 1, 0, 0))[3] for ns in (a, b)
    ] != [0, 1]:
        raise ValueError("lost repeated-destination counterexample")

    # With distinct locations in each array, only column 0 of row 1 can
    # see an earlier write. In each example all four pulse observations
    # agree, while the given state distinguishes the schedules.
    d = Layout(((0, 1), (2, 3)), ((2, 4), (5, 6)))

    def no_background(x):
        return 1, x[0] ^ x[1]

    def no_spot(x):
        return x[0] & x[1], 0

    for f, state in [(no_background, (0,) * 7), (no_spot, (0, 0, 1, 1, 0, 0, 0))]:
        for j in range(2):
            for src in d.src[j]:
                mark = tuple(int(i == src) for i in range(7))
                outputs = [d.buffered(ns, f, mark) for ns in (merged, split)]
                if len({all(o[i] == 0 for i in d.dst[j]) for o in outputs}) != 1:
                    raise ValueError("unexpected distinguishing impulse")
        if d.buffered(split, f, state) == d.buffered(merged, f, state):
            raise ValueError(f"lost {f.__name__} counterexample")

    # Same advertised turn, but a streaming copy overwrites an unread input.
    d = Layout(((0,), (1,)), ((1,), (2,)))
    early = [0, 1, 0]
    expected = d.buffered(merged, identity, early)
    for src, dst in zip(d.src, d.dst, strict=True):
        early[dst[0]] = early[src[0]]
    if early[2] != 0 or expected[2] != 1:
        raise ValueError("lost read-before-write counterexample")


def exact_third(total):
    q, r = divmod(total, 3)
    if r:
        raise ValueError("example left the exact integral domain")
    return q


def reflect3(x):
    padded = (x[0], *x, x[-1])
    return tuple(exact_third(sum(padded[i : i + 3])) for i in range(len(x)))


def interleaved(initial, width, shift):
    """One group of 16. Snapshot into lanes and roll the sums in storage order."""
    block = [initial[j * width + k] for k in range(width) for j in range(16)]
    block = block[:16] + block + block[-16:]
    sums = [block[j] + block[j + 16] + block[j + 32] for j in range(16)]
    out = list(initial)
    for k in range(width):
        for j in range(16):
            if k:
                sums[j] += block[(k + 2) * 16 + j] - block[(k - 1) * 16 + j]
            out[shift + j * width + k] = exact_third(sums[j])
    return tuple(out)


def applications():
    # LineBatch.larger_buffer_differs, including no-op turns.
    d = Layout(tuple((j + 2,) for j in range(5)), tuple((2 * j,) for j in range(5)))
    ns = [(3, 2), (0, 3, 0, 2, 0), (4, 1)]
    if [d.buffered(s, lambda x: x, range(9))[8] for s in ns] != [6, 6, 5]:
        raise ValueError("lost larger-buffer witness")
    # Only the final boundary matters. Drop every other cut.
    probes = d.probes()
    table = truth(probes, range(1, 5))
    for target in table:
        plan = minimize(probes, target)
        check_plan(probes, table, target, plan)
        if plan.cuts != target & {4} or plan.visible + plan.invisible != (4,):
            raise ValueError("wrong five-row certificate")

    # 16 contiguous lines, size 3, reflect. These partial aliases are
    # counterfactuals excluded by the current capacity.h fast path.
    w = 2048
    slots = 256000 // (8 * (w + 2))
    if slots != 15:
        raise ValueError("wrong stock capacity")
    for shift in (1, w):
        src = tuple(batched(range(16 * w), w))
        dst = tuple(batched(range(shift, shift + 16 * w), w))
        d = Layout(src, dst)
        probes = d.probes()
        for i, span in enumerate(probes):
            j, k = divmod(i, w)
            if span != (frozenset({j}) if j and k < shift else frozenset()):
                raise ValueError("wrong boundary for shifted input")
        # Each interior cut has a singleton probe, so toggling just that
        # cut forces one test of its own. In the row shift each has w copies.
        for target in (frozenset({slots}), frozenset()):
            plan = minimize(probes, target)
            tests = plan.visible + plan.invisible
            if (
                plan.cuts != target
                or plan.visible != tuple(j * w for j in sorted(target))
                or sorted(tests) != list(range(w, 16 * w, w))
            ):
                raise ValueError("wrong shifted-layout certificate")

        # Mark row 15 at its first word. An output from row 14 erases the
        # mark just when the buffer ends there. All sums and means are exact.
        initial = [0] * (16 * w + shift)
        initial[15 * w] = 3
        stock = d.buffered((slots, 1), reflect3, initial)
        grouped = interleaved(initial, w, shift)
        if grouped != d.buffered((16,), reflect3, initial):
            raise ValueError("interleaved and scalar snapshots disagree")
        end = shift + 15 * w
        if any(stock) or grouped != (0,) * end + (2, 1) + (0,) * (w - 2):
            raise ValueError("lost 15+1 versus 16 impulse")


def controls():
    # Deleting forbidden points can identify unequal intervals or make
    # holes in incomparable remainders. Include both in explicit checks.
    for middle in (2, 3):
        probes = (
            frozenset(range(1, middle + 1)),
            frozenset(range(middle, 2 * middle)),
            frozenset({middle - 1}),
            frozenset({middle + 1}),
        )
        target = frozenset({middle})
        table = truth(probes, range(1, 2 * middle))
        realize(2 * middle, probes, table)
        check_plan(probes, table, target, minimize(probes, target))

    probes = tuple(map(frozenset, ((1,), (2,), (2,), ())))
    target = frozenset({2})
    table = truth(probes, range(1, 4))
    bad = [
        ("incomplete forbidden cover", Plan((), (1,), target)),
        ("nonminimal forbidden cover", Plan((0, 3), (1,), target)),
        ("missed rival schedule", Plan((0,), (), target)),
        ("invalid probe selection", Plan((0,), (1, 1), target)),
        ("nonminimal probe certificate", Plan((0,), (1, 2), target)),
        ("wrong replacement schedule", Plan((0,), (1,), frozenset({1, 2}))),
        ("nonminimal replacement schedule", Plan((0,), (1,), frozenset({2, 3}))),
    ]
    cases: list[tuple[str, Callable[..., object], tuple]] = [
        ("repeated destination", Layout(((0,), (1,)), ((0,), (0,))).probes, ()),
        ("noninterval probe", minimize, ((frozenset({1, 3}),), target)),
    ]
    for reason, plan in bad:
        cases.append((reason, check_plan, (probes, table, target, plan)))
    for reason, test, args in cases:
        try:
            test(*args)
        except ValueError as e:
            if str(e) != reason:
                raise
        else:
            raise ValueError(f"missed control for {reason}")
    return len(cases)


if __name__ == "__main__":
    rejected = controls()
    counterexamples()
    applications()
    layouts, trials, pulses = storage_audit()
    families, targets = interval_audit()
    print(
        f"Line visibility passed {layouts} layouts, {trials} final states, {pulses} impulses, "
        f"{families} interval families, {targets} targets, two shifts, "
        f"five counterexamples and {rejected} negative controls"
    )
