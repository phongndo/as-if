"""Exact finite search for identifying a buffered, one-row-shifted copy.

Each query starts fresh. Its input rows each have one binary color, preserved
by the line operation. Its answer contains every output row color. The unknown
ordered partition is fixed across queries. No scratch or timing is observed.
"""

from collections import deque
from collections.abc import Callable
from functools import cache
from itertools import accumulate, combinations, pairwise, product
from math import comb, inf


def partitions(n):
    """Enumerate positive turn lengths directly."""
    if n == 0:
        yield ()
    for w in range(1, n + 1):
        for rest in partitions(n - w):
            yield (w, *rest)


def run(image, schedule):
    if not image or any(x not in (0, 1) for x in image):
        raise ValueError("expected nonempty binary rows")
    if any(w <= 0 for w in schedule) or sum(schedule) != len(image):
        raise ValueError("expected a positive partition")
    storage = [*image, -1]
    lo = 0
    for w in schedule:
        hi = lo + w
        # Slicing snapshots a whole turn. Later turns read the same allocation.
        storage[lo + 1 : hi + 1] = storage[lo:hi]
        lo = hi
    return tuple(storage[1:])


def experiment(n):
    schedules = tuple(partitions(n))
    if len(set(schedules)) != len(schedules) or len(schedules) != 1 << (n - 1):
        raise ValueError("incomplete partition domain")
    table = {
        x: tuple(run(x, s) for s in schedules) for x in product(range(2), repeat=n)
    }
    return schedules, table


def check_rows(schedules, table):
    """Only a turn's first input can come from the preceding output."""
    for i, schedule in enumerate(schedules):
        cuts = set(accumulate(schedule))
        for x, answers in table.items():
            y = answers[i]
            if len(y) != len(x) or any(
                y[j] != (y[j - 1] if j in cuts else x[j]) for j in range(len(x))
            ):
                raise ValueError("wrong shifted copy")


def split(outputs):
    """Group schedule indices by identical full answers, using integer bitsets."""
    blocks = {}
    for i, y in enumerate(outputs):
        blocks[y] = blocks.get(y, 0) | (1 << i)
    return tuple(sorted(blocks.values()))


def adaptive(table):
    # Two queries inducing exactly the same blocks give identical choices
    # of continuation. Keep one copy of each partition.
    queries = tuple(dict.fromkeys(split(ys) for ys in table.values()))

    @cache
    def depth(candidates):
        if candidates.bit_count() <= 1:
            return 0
        best = inf
        for blocks in queries:
            children = [s for b in blocks if (s := b & candidates)]
            if len(children) == 1:
                continue  # The query leaves all candidates possible.
            # Each smaller child chooses its own optimal continuation.
            best = min(best, 1 + max(map(depth, children)))
        return best

    count = len(next(iter(table.values())))
    result = depth((1 << count) - 1)
    return result, depth.cache_info().currsize


def ties(values):
    """Bit i records equality of the i-th unordered pair."""
    return sum(1 << i for i, (x, y) in enumerate(combinations(values, 2)) if x == y)


def fixed(table):
    """Close under appending any image, including repeats, with no depth cap.

    A row pair has equal codes exactly while no image has separated it.
    Independently a schedule pair is ambiguous while all answers agree.
    Their two sets of remaining ties suffice to extend the experiment.
    """
    steps = tuple(dict.fromkeys((ties(x), ties(ys)) for x, ys in table.items()))
    image, outputs = next(iter(table.items()))
    start = (1 << comb(len(image), 2)) - 1, (1 << comb(len(outputs), 2)) - 1
    distance = {start: 0}
    queue = deque([start])
    while queue:
        rows, schedules = queue.popleft()
        if bool(rows) != bool(schedules):
            raise ValueError("fixed-query criterion failed")
        for r, s in steps:
            child = rows & r, schedules & s
            if child not in distance:
                distance[child] = distance[rows, schedules] + 1
                queue.append(child)
    return distance.get((0, 0), inf), len(distance)


def check_code(n, schedules, table, images):
    """A cut changes the row's code to one from strictly earlier in the input."""
    for i, target in enumerate(schedules):
        cuts = [j for j in range(1, n) if any(table[x][i][j] != x[j] for x in images)]
        if tuple(b - a for a, b in pairwise((0, *cuts, n))) != target:
            raise ValueError("incorrect schedule decoding")


def target_image(target):
    """Predict the previous target output before issuing the single query."""
    boundaries = set(accumulate(target))
    previous = 0
    image = [0]
    for j in range(1, sum(target)):
        image.append(1 - previous)
        if j not in boundaries:
            previous = image[-1]
    return tuple(image)


def check_target(table, index, image):
    ys = table[image]
    y = ys[index]
    if ys.count(y) != 1:
        raise ValueError("ambiguous target probe")
    if image[0] != 0 or any(a == b for a, b in zip(image[1:], y[:-1], strict=True)):
        raise ValueError("wrong color after a target output")
    # Check necessity too. Over the binary alphabet only the complement
    # of this image can also isolate the same target.
    isolating = {
        x for x, outputs in table.items() if outputs.count(outputs[index]) == 1
    }
    if isolating != {image, tuple(1 - a for a in image)}:
        raise ValueError("wrong family of isolating probes")


def controls():
    schedules, table = experiment(3)
    # Opposite adjacent input colors need not differ from the previous
    # output. The first turn hides row 1 and the last cut becomes invisible.
    alternating = (0, 1, 0)
    i = schedules.index((1, 1, 1))
    j = schedules.index((1, 2))
    if not table[alternating][i] == table[alternating][j] == (0, 0, 0):
        raise ValueError("lost alternating-color counterexample")
    cases: list[tuple[str, Callable[..., object], tuple]] = [
        ("expected nonempty binary rows", run, ((0, 2), (2,))),
        ("expected a positive partition", run, ((0, 1), (1,))),
        ("expected a positive partition", run, ((0, 1), (2, 0))),
        ("ambiguous target probe", check_target, (table, i, alternating)),
        (
            "incorrect schedule decoding",
            check_code,
            (3, schedules, table, (alternating,)),
        ),
    ]
    # Reading every row from immutable input or forwarding writes inside
    # a turn both erase all information about the schedule.
    for broken in (
        {x: (x,) * len(schedules) for x in table},
        {x: ((x[0],) * len(x),) * len(schedules) for x in table},
    ):
        if adaptive(broken)[0] != inf:
            raise ValueError("identified an unobservable schedule")
        cases.append(("wrong shifted copy", check_rows, (schedules, broken)))
        cases.append(("fixed-query criterion failed", fixed, (broken,)))
    # Conversely a model that leaks the boundary flags on a black image
    # would spuriously allow a one-query solution.
    leaked = dict(table)
    flags = [set(accumulate(s)) for s in schedules]
    leaked[0, 0, 0] = tuple((0, int(1 in cuts), int(2 in cuts)) for cuts in flags)
    if adaptive(leaked)[0] != 1:
        raise ValueError("missed the leaked schedule")
    cases.append(("wrong shifted copy", check_rows, (schedules, leaked)))
    cases.append(("fixed-query criterion failed", fixed, (leaked,)))
    for reason, test, args in cases:
        try:
            test(*args)
        except ValueError as e:
            if str(e) != reason:
                raise
        else:
            raise ValueError(f"missed control for {reason}")
    return len(cases)


def exhaustive():
    depths = []
    targets = responses = adaptive_states = fixed_states = 0
    for n in range(1, 9):
        schedules, table = experiment(n)
        check_rows(schedules, table)
        expected = (n - 1).bit_length()
        planes = tuple(
            tuple((j >> bit) & 1 for j in range(n)) for bit in range(expected)
        )
        check_code(n, schedules, table, planes)
        for i, s in enumerate(schedules):
            check_target(table, i, target_image(s))
        a, candidates = adaptive(table)
        b, pairs = fixed(table)
        if a != expected or b != expected:
            raise ValueError(f"n={n} has adaptive depth {a} and fixed depth {b}")
        depths.append(str(a))
        targets += len(schedules)
        responses += len(schedules) * len(table)
        adaptive_states += candidates
        fixed_states += pairs
    totals = targets, responses, adaptive_states, fixed_states
    if totals != (255, 43690, 3280, 5295):
        raise ValueError(f"incomplete identification domain {totals}")
    return (
        f"n=1..8, depths {'/'.join(depths)}, {targets} target probes, "
        f"{responses} responses, {adaptive_states} adaptive states, "
        f"{fixed_states} fixed states"
    )


if __name__ == "__main__":
    rejected = controls()
    print(f"Line identification passed {exhaustive()} and {rejected} negative controls")
