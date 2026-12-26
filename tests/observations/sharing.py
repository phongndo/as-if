"""Finite checks of shared choices, fresh threshold reads and token pruning.

Each criterion faces direct execution on a finite box. Source relations
and token sets are nonempty. Trees include unreachable subtrees. The
fresh-read test draws anew at every step. A token keeps its value.
"""

from itertools import combinations, pairwise, product, repeat


def require(ok, message):
    if not ok:
        raise ValueError(message)


def subsets(xs, limit=None):
    for n in range(1, (len(xs) if limit is None else limit) + 1):
        yield from combinations(xs, n)


def call_contracts():
    """Compare each input bit separately. None records an abnormal exit."""
    bits = (0, 1)
    sources = [set(), *map(set, subsets(list(product(bits, bits))))]
    targets = [set(), *map(set, subsets(list(product(bits, (*bits, None)))))]

    def at(calls, i):
        return {answer for x, answer in calls if x == i}

    safe = wrong_input = missing = abort = 0
    for source, target in product(sources, targets):
        local = all(at(target, i) <= at(source, i) for i in bits)
        require(local == (target <= source), "lost a public input")
        progress = all(at(target, i) for i in bits)
        returned = {(x, v) for x, v in target if v is not None}
        result = returned <= source
        total = progress and all(v is not None for _, v in target)
        require((progress and local) == (total and result), "unaccounted exit")
        safe += progress and local
        missing += local and not progress
        abort += progress and result and not total
        wrong_input += not local and {v for _, v in target} <= {v for _, v in source}
    return safe, wrong_input, missing, abort


def partitions(width):
    # Canonical group names in order of first use, including the empty map.
    return [
        g
        for g in product(range(width), repeat=width)
        if tuple(dict.fromkeys(g)) == tuple(range(len(set(g))))
    ]


def split(rows, group):
    for choices in product(rows, repeat=len(set(group))):
        yield tuple(choices[g][i] for i, g in enumerate(group))


def linkage(rows, width):
    """All legal two-trace swaps, independent of the candidate grouping."""
    cuts = [
        mask
        for mask in product((False, True), repeat=width)
        if all(
            tuple(x[i] if take else y[i] for i, take in enumerate(mask)) in rows
            for x, y in product(rows, repeat=2)
        )
    ]
    return {
        (i, j)
        for i, j in combinations(range(width), 2)
        if all(p[i] == p[j] for p in cuts)
    }


def sharing():
    cases = safe = nested = threshold = 0
    # All Boolean relations through width 3, also width 4 up to four
    # tuples, and every binary relation on a three-symbol alphabet.
    for width, alphabet in ((0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (2, 3)):
        words = tuple(product(range(alphabet), repeat=width))
        groups = partitions(width)
        for relation in subsets(words, 4 if width == 4 else None):
            rows = set(relation)
            links = linkage(rows, width)
            if alphabet == 2:
                supports = [{r for r in rows if r[i]} for i in range(width)]
                if all(a <= b or b <= a for a, b in combinations(supports, 2)):
                    varying = [
                        i for i, s in enumerate(supports) if 0 < len(s) < len(rows)
                    ]
                    require(links == set(combinations(varying, 2)), "nested linkage")
                    nested += 1
            for group in groups:
                ok = all(trace in rows for trace in split(rows, group))
                keep = all(group[i] == group[j] for i, j in links)
                require(ok == keep, f"wrong split {relation} {group}")
                cases += 1
                safe += ok

    groups = partitions(3)
    for s in subsets(range(4)):
        for edges in product(range(4), repeat=3):
            rows = {tuple(x <= e for e in edges) for x in s}
            for group in groups:
                varying = {
                    g for g, e in zip(group, edges, strict=True) if min(s) <= e < max(s)
                }
                ok = set(split(rows, group)) == rows
                require(ok == (len(varying) <= 1), "threshold split")
                threshold += 1

    parity = {r for r in product(range(2), repeat=3) if sum(r) % 2 == 0}
    mixed = set(split(parity, (0, 1, 2)))
    for i, j in combinations(range(3), 2):
        require(
            {(r[i], r[j]) for r in parity} == set(product(range(2), repeat=2)), "pair"
        )
    require(
        len(mixed - parity) == 4 and len(linkage(parity, 3)) == 3, "pairwise shortcut"
    )
    # OR loses information about whether the two threshold results agree.
    rows = {(0, 0), (1, 1)}
    mixed = set(split(rows, (0, 1)))
    require(
        rows < mixed and set(map(any, rows)) == set(map(any, mixed)), "postprocessing"
    )
    require(all(a == b for a, b in rows) and (1, 0) in mixed, "distinguishing observer")
    # With no source choices and no groups the one empty target assignment
    # has no witness, although keeping linked pairs together is vacuous.
    require(set(split((), ())) == {()} and not linkage(set(), 0), "inhabitance")
    return cases, safe, nested, threshold


def trees(tests, outputs, limit):
    """All ordered binary trees by internal node count, including repetitions."""
    levels = [tuple(outputs)]
    yield from levels[0]
    for n in range(limit):
        level = tuple(
            node
            for i in range(n + 1)
            for node in product(tests, levels[i], levels[n - i])
        )
        levels.append(level)
        yield from level


def inorder(t):
    if isinstance(t, int):
        return ()
    k, yes, no = t
    return (*inorder(yes), k, *inorder(no))


def threshold_run(t, ranks):
    while not isinstance(t, int):
        k, yes, no = t
        t = yes if next(ranks) <= k else no
    return t


def fresh(t, s):
    # One fresh rank per executed step. Unused suffix choices have no effect.
    return {threshold_run(t, iter(v)) for v in product(s, repeat=len(inorder(t)))}


def spectrum():
    cases = strict = excess = ghosts = 0
    attained = set()
    # Obtain f on every deterministic rank before restricting the allowed
    # choices. This exercises all Boolean labelings of all these trees.
    for t in trees(range(4), range(2), 3):
        f = tuple(threshold_run(t, repeat(i)) for i in range(4))
        ordered = all(a < b for a, b in pairwise(inorder(t)))
        if ordered:
            attained.add(f)
        for s in subsets(range(4)):
            hull = set(f[min(s) : max(s) + 1])
            observed = fresh(t, s)
            require(hull <= observed, f"missing interior answer {t} {s}")
            require(not ordered or observed == hull, f"extra ordered answer {t} {s}")
            if len(s) > 2:
                require(fresh(t, (min(s), max(s))) == observed, "endpoint simulation")
            cases += 1
            strict += ordered
            excess += hull < observed
            ghosts += {f[i] for i in s} < hull
    require(attained == set(product(range(2), repeat=4)), "unrepresented function")

    require(fresh((1, (0, 0, 1), (2, 2, 3)), (0, 3)) == set(range(4)), "four ranks")
    island = (0, 0, (1, 1, 0))
    require(
        fresh(island, (0, 2)) == {0, 1}
        and {threshold_run(island, repeat(x)) for x in (0, 2)} == {0},
        "sparse ghost",
    )
    # Even a nondecreasing list of tests fails with duplicate boundaries.
    # Distinct but unsorted tests fail too. Both trees always return zero
    # on a fixed rank. Fresh reads can enter the impossible middle leaf.
    for t in ((0, (0, 0, 1), 0), (0, (1, 0, 1), 0)):
        require(
            {threshold_run(t, repeat(x)) for x in range(3)} == {0}
            and fresh(t, range(3)) == {0, 1},
            "redundant threshold",
        )
    return cases, strict, excess, ghosts


def execute(t, values):
    """A predicate is a subset mask. Every visit uses the token's fixed value."""
    trace = []
    while not isinstance(t, int):
        (token, mask), yes, no = t
        answer = (mask >> values[token]) & 1
        trace.append((token, mask, answer))
        t = yes if answer else no
    return t, trace


def prune(t, f, domains):
    """Return a single token and program or reject an unforced reachable leaf."""
    if isinstance(t, int):
        for i, domain in enumerate(domains):
            if all(f[x] == t for x in domain):
                return i, t
        return None
    probe, yes, no = t
    i, mask = probe
    keep = {}
    for bit, child in enumerate((no, yes)):
        part = tuple(x for x in domains[i] if (mask >> x) & 1 == bit)
        if part:
            restricted = (*domains[:i], part, *domains[i + 1 :])
            result = prune(child, f, restricted)
            if result is None:
                return None
            keep[bit] = result
    # Discard this probe only after validating every reachable branch.
    for j, subtree in keep.values():
        if i != j:
            return j, subtree
    # An unreachable arm can be filled arbitrarily. Keep even a forced
    # query of i because it is still observable in the projection.
    return i, (probe, keep.get(1, (i, 0))[1], keep.get(0, (i, 0))[1])


def only(t, i):
    return isinstance(t, int) or t[0][0] == i and only(t[1], i) and only(t[2], i)


def projected(solution, f, runs):
    i, reduced = solution
    if not only(reduced, i):
        return False
    for x, y in enumerate(f):
        out, trace = execute(reduced, (x,) * (i + 1))
        if out != y or not any(
            values[i] == x
            and answer == y
            and [p for p in original if p[0] == i] == trace
            for values, (answer, original) in runs.items()
        ):
            return False
    return True


def obligations(f, tokens):
    # Direct quantification over all nonempty C, not just singletons or
    # the whole domain. Do not assume the leaf criterion in this oracle.
    for c in subsets(range(len(f))):
        allowed = {f[x] for x in c}
        for values in product(c, repeat=tokens):
            yield values, allowed


def verify(t, f, tokens, runs, checks):
    valid = all(runs[v][0] in allowed for v, allowed in checks)
    solution = prune(t, f, (tuple(range(len(f))),) * tokens)
    require(valid == (solution is not None), f"wrong admission {t} {f}")
    if solution is not None:
        require(projected(solution, f, runs), f"bad projected trace {t} {f}")
    return solution


def pruning():
    cases = valid = 0
    # All nonconstant Boolean predicates on X, all f and all leaf labels.
    for size, tokens, nodes in ((2, 3, 3), (3, 2, 2)):
        xs = range(size)
        probes = tuple(product(range(tokens), range(1, (1 << size) - 1)))
        specs = {f: tuple(obligations(f, tokens)) for f in product(xs, repeat=size)}
        for t in trees(probes, xs, nodes):
            runs = {v: execute(t, v) for v in product(xs, repeat=tokens)}
            for f, checks in specs.items():
                valid += verify(t, f, tokens, runs, checks) is not None
                cases += 1
    return cases, valid


def pruning_controls():
    def check(t, n, tokens):
        identity = tuple(range(n))
        runs = {v: execute(t, v) for v in product(identity, repeat=tokens)}
        return verify(t, identity, tokens, runs, obligations(identity, tokens)), runs

    # Without a token, a constant program can satisfy the specification
    # although there is no token to retain.
    require(
        all(0 in allowed for _, allowed in obligations((0, 0), 0))
        and prune(0, (0, 0), ()) is None,
        "empty token set",
    )

    # Every diagonal and full-set check passes. C = {0, 1} exposes the bug.
    bad = ((0, 1), ((1, 2), 2, 0), ((0, 2), 1, 2))
    result, runs = check(bad, 3, 2)
    require(
        result is None
        and runs[0, 1][0] == 2
        and all(runs[x, x][0] == x for x in range(3)),
        "proper subset",
    )

    # Refreshing the same token would expose 2. Removing the repeated
    # test keeps every answer but destroys the projected probe history.
    repeated = ((0, 1), ((0, 1), 0, 2), 1)
    refreshed = ((0, 1), ((1, 1), 0, 2), 1)
    result, runs = check(repeated, 2, 1)
    require(
        result is not None
        and execute(refreshed, (0, 1))[0] == 2
        and not projected((0, ((0, 1), 0, 1)), (0, 1), runs),
        "erased forced read",
    )

    def lookup(token, arms):
        if len(arms) == 1:
            return arms[0]
        return ((token, 1 << (len(arms) - 1)), arms[-1], lookup(token, arms[:-1]))

    # The first probe selects which other token supplies the answer.
    # A projected witness on each input need not be a diagonal run.
    xs = tuple(range(4))
    switch = ((0, 3), lookup(1, xs), lookup(2, xs))
    result, runs = check(switch, 4, 3)
    diagonal = {v: r for v, r in runs.items() if len(set(v)) == 1}
    require(
        result is not None
        and result[0] in (1, 2)
        and not projected(result, xs, diagonal),
        "adaptive token selection",
    )

    # Cyclic selector. Neither fixing a row nor fixing a column gives
    # the identity. Hidden choices may have to depend on the retained input.
    table = ((0, 0, 2), (0, 1, 1), (2, 1, 2))
    cyclic = (
        (0, 1),
        ((1, 4), 2, 0),
        ((1, 1), ((0, 2), 0, 2), ((0, 2), 1, ((1, 2), 1, 2))),
    )
    result, runs = check(cyclic, 3, 2)
    require(
        result is not None
        and all(runs[x, y][0] == table[x][y] for x, y in runs)
        and [p[0] for p in runs[2, 2][1]] == [0, 1, 0, 1]
        and (0, 1, 2) not in (*table, *zip(*table, strict=True)),
        "fixed completion",
    )


def main():
    # Per input there are 9 pairs related by inclusion, 5 with a
    # nonempty target and 14 if it may additionally abort. Pooling
    # inputs gives 13 choices per output instead.
    calls = call_contracts()
    require(
        calls == (5**2, 13**2 - 9**2, 9**2 - 5**2, 14**2 - 5**2),
        f"call contract coverage {calls}",
    )
    print(
        f"Call contracts, 1024 pairs, {calls[0]} total refinements, "
        f"{calls[1]} input swaps, {calls[2]} missing inputs, {calls[3]} hidden aborts"
    )
    pruning_controls()
    groups, trees, programs = sharing(), spectrum(), pruning()
    require(groups == (40071, 6077, 341, 4800), f"sharing coverage {groups}")
    require(trees == (80910, 6510, 5486, 926), f"spectrum coverage {trees}")
    require(programs == (284477, 19913), f"pruning coverage {programs}")
    print(
        f"Choice sharing checked {groups[0]} relation splits, {groups[3]} threshold splits, "
        f"{trees[0]} spectra, {programs[1]} valid of {programs[0]} pruning cases"
    )


if __name__ == "__main__":
    main()
