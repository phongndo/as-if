"""Check winner search when a probe discloses its price after payment.

The adversary fixes both vectors before a policy is drawn. Scores and prices
range over a Cartesian product, prices over the integers 1 through R. The
leader at the floors also leads at the ceilings. There are q > 0 rivals that
can beat its floor. The smallest index wins a tie.

For D = max(q-1, R+(q-1)/2), the proposed ratio to the cheapest certificate
is 1 + R*D/(R+q*D). With prices hidden throughout execution, replace D by
B = max(q*R-1, R*(q+1)/2). The additive excess R*B/(R+B) stays sharp in
both games, as in HeadWeighted/Feedback/Core.lean. These are finite synthetic
games. No model scores or elapsed times are involved.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product

from head_queries import certificates, partition, score_search


def survey(lo, hi, scores, h, order, prices):
    """None hides every price. Only a paid reply can end a survey early."""
    lower, upper = list(lo), list(hi)
    for count, i in enumerate(order, 1):
        lower[i] = upper[i] = scores[i]
        strong = (scores[i], -i) > (lo[h], -h)
        expensive = prices is not None and prices[i] > 1
        if strong or (expensive and count < len(order)):
            winner, tail = score_search(lower, upper, scores)
            return winner, order[:count] + tail
    return h, order


def bill(probes, prices):
    return sum(prices[i] for i in probes)


def charge(tree, result, scores, prices, valid, reveal):
    """Equal observations must give the same next action on every input."""
    winner, probes = result
    if winner != scores.index(max(scores)) or tuple(sorted(probes)) not in valid:
        raise ValueError(f"unsound or repeated probes at {scores, prices, result}")
    prefix = ()
    for i in (*probes, None):
        if tree.setdefault(prefix, i) != i:
            raise ValueError(f"action depends on an unseen reply at {prefix}")
        if i is not None:
            prefix += ((i, scores[i], prices[i] if reveal else None),)
    return bill(probes, prices)


def minimum(rows, cases, reveal):
    """Least weighted cost of any sound deterministic tree.

    Only cases with positive mass contribute to cost. Keep *all* compatible
    scores for stopping. Each missing branch can always finish by reading
    every remaining label. A repeat would pay again for a known reply.
    """

    @cache
    def visit(remaining, possible, support):
        if len({s.index(max(s)) for s in possible}) == 1:
            return 0
        costs = []
        for i in remaining:
            groups = defaultdict(list)
            cost = 0
            for mass, scores, prices in support:
                cost += mass * prices[i]
                reply = scores[i], prices[i] if reveal else None
                groups[reply].append((mass, scores, prices))
            rest = tuple(j for j in remaining if j != i)
            for (value, _), group in groups.items():
                child = tuple(s for s in possible if s[i] == value)
                cost += visit(rest, child, tuple(group))
            costs.append(cost)
        return min(costs)

    result = visit(tuple(range(len(rows[0]))), rows, cases)
    visit.cache_clear()
    return result


def adversary(lo, hi, h, rivals, top, d, hit, game):
    """The floor and high masses are proportional to d and 2R.

    On the floor the leader is expensive. With feedback, the hit family
    hides a single expensive strong rival among cheap weak replies. The
    miss raises the leader alone. For an additive budget even the weak
    rivals on the floor can be expensive.
    """
    q = len(rivals)
    floor = tuple(
        top if i == h or (game == "additive" and i in rivals) else 1
        for i in range(len(lo))
    )
    yield q * d, lo, floor
    for j in rivals if hit else (h,):
        row = tuple(hi[i] if i in (h, j) else x for i, x in enumerate(lo))
        prices = tuple(
            top if i in rivals and (i == j or game != "feedback") else 1
            for i in range(len(lo))
        )
        yield 2 * top * (1 if hit else q), row, prices


def certificate(valid, prices):
    return min(bill(probes, prices) for probes in valid)


def lower(rows, valid, top, games, totals):
    """Minimize against each active high family separately, including ties."""
    lo, hi = rows[0], rows[-1]
    h, _, rivals = partition(lo, hi)
    q = len(rivals)
    for name, risks, multiplier in games:
        d = max(risks)
        additive = name == "additive"
        for hit, risk in zip((True, False), risks, strict=True):
            if risk != d:
                continue
            cases = tuple(adversary(lo, hi, h, rivals, top, d, hit, name))
            ks = [certificate(valid[x], prices) for _, x, prices in cases]
            if ks != [q * (top if additive else 1)] + [1] * (len(cases) - 1):
                raise ValueError(f"wrong {name} witness certificates {ks}")
            masses = [m for m, _, _ in cases]
            base = sum(m * k for m, k in zip(masses, ks, strict=True))
            budget = sum(masses) if additive else base
            for reveal in (True, False) if additive else (name == "feedback",):
                extra = minimum(rows, cases, reveal) - base
                if extra * (2 * top + multiplier * d) != top * d * budget:
                    raise ValueError(
                        f"{name} tree minimum failed at {lo, hi, top, hit}"
                    )
                totals["hit" if hit else "miss"] += 1


def check(rows, top, totals):
    lo, hi = rows[0], rows[-1]
    h, above, rivals = partition(lo, hi)
    q = len(rivals)
    if above or not q or top < 1:
        raise ValueError("need a positive price cap, middle rivals and no upper rivals")
    valid, _ = certificates(rows)
    # Twice the risks of a hit and a miss. In the hidden game both types
    # of high witness have every rival priced at R.
    visible = 2 * top + q - 1, 2 * (q - 1)
    hidden = (q + 1) * top, 2 * (q * top - 1)
    if (max(visible) < max(hidden)) != (q > 1 and top > 1):
        raise ValueError("wrong strict improvement boundary")

    # The same blind survey pair suffices for both additive games. The
    # three draw weights are multiplier*d, R, R. Clear their denominator.
    games = (
        ("feedback", visible, q),
        ("hidden", hidden, q),
        ("additive", hidden, 1),
    )
    trees = [{} for _ in range(5)]
    tight = set()
    orders = rivals, rivals[::-1]
    for scores in rows:
        search = score_search(lo, hi, scores)
        blind = [survey(lo, hi, scores, h, order, None) for order in orders]
        for prices in product(range(1, top + 1), repeat=len(lo)):
            k = certificate(valid[scores], prices)
            paths = [survey(lo, hi, scores, h, order, prices) for order in orders]
            leader, forward, reverse, left, right = (
                charge(tree, path, scores, prices, valid[scores], i in (1, 2)) - k
                for i, (tree, path) in enumerate(
                    zip(trees, (search, *paths, *blind), strict=True)
                )
            )
            for name, risks, multiplier in games:
                d = max(risks)
                pair = forward + reverse if name == "feedback" else left + right
                cost = multiplier * d * leader + top * pair
                target = top * d * (1 if name == "additive" else k)
                if cost > target:
                    raise ValueError(
                        f"{name} excess {cost} > {target} at {scores, prices, k}"
                    )
                if cost == target:
                    tight.add(name)
            totals["inputs"] += 1

    if tight != {"feedback", "hidden", "additive"}:
        raise ValueError(f"unattained upper bound at {lo, hi, top}, tight {tight}")
    lower(rows, valid, top, games, totals)
    totals["boxes"] += 1


def controls():
    rows = tuple(product((0, 1), repeat=4))
    lo, hi = rows[0], rows[-1]
    first = (1, 2, 3)
    # Both positive-mass cases have winner 0, so stopping on the support
    # alone would charge zero. After buying one rival, a feedback tree can
    # distinguish these two cases on price alone. A hidden-price tree cannot.
    hidden = tuple(adversary(lo, hi, 0, first, 2, 10, False, "hidden"))
    if (minimum(rows, hidden, False), minimum(rows, hidden, True)) != (162, 126):
        raise ValueError("the tree saw the support or the wrong price information")
    # At q=3, R=2 the weights 9,1,1 give ratio 17/11. Ignoring a paid
    # price or using just one direction reaches 19/11 on different inputs.
    scores = (1, 0, 0, 1)
    valid, _ = certificates(rows)
    leader = score_search(lo, hi, scores)[1]
    for prices, observe, reverse, expected in (
        ((1, 2, 2, 2), True, True, 15),
        ((1, 1, 1, 2), True, True, 17),
        ((1, 2, 2, 2), False, True, 19),
        ((1, 1, 1, 2), True, False, 19),
    ):
        orders = first, first[::-1] if reverse else first
        costs = [
            bill(
                survey(lo, hi, scores, 0, order, prices if observe else None)[1], prices
            )
            for order in orders
        ]
        total = 9 * bill(leader, prices) + sum(costs)
        ratio = Fraction(total, 11 * certificate(valid[scores], prices))
        if ratio != Fraction(expected, 11):
            raise ValueError(
                f"wrong survey ratio {ratio} at {prices, observe, reverse}"
            )
    # Retune both weights for the comparison with the best hidden strategy.
    high = (1, 0, 0, 0)
    prices = (1, 2, 2, 2)
    score = bill(score_search(lo, hi, high)[1], prices)
    pair = sum(
        bill(survey(lo, hi, high, 0, order, None)[1], prices)
        for order in (first, first[::-1])
    )
    if Fraction(9 * score + pair, 11 * certificate(valid[high], prices)) != Fraction(
        21, 11
    ):
        raise ValueError("wrong fixed-weight hidden-price ratio")
    for row in rows:
        orders = first, first[::-1]
        visits = [survey(lo, hi, row, 0, order, None)[1] for order in orders]
        for price in product((1, 2), repeat=4):
            total = 9 * bill(score_search(lo, hi, row)[1], price)
            total += sum(bill(path, price) for path in visits)
            if total > 21 * certificate(valid[row], price):
                raise ValueError("fixed-weight hidden-price witness is not worst")
    if Fraction(15 * score + pair, 17 * certificate(valid[high], prices)) != Fraction(
        27, 17
    ):
        raise ValueError("wrong retuned hidden-price ratio")
    if survey(lo, hi, lo, 0, first, (2, 1, 1, 2)) != (0, first):
        raise ValueError("the last weak reply triggered an unnecessary leader query")
    # These two paths are individually valid. They cannot both belong to
    # a tree that sees scores alone, since the first score is identical.
    tree = {}
    for prices in ((2, 2, 1, 1), (2, 1, 1, 1)):
        path = survey(lo, hi, lo, 0, first, prices)
        try:
            charge(tree, path, lo, prices, valid[lo], False)
        except ValueError as error:
            if "unseen reply" not in str(error):
                raise
            break
    else:
        raise ValueError("accepted a price-dependent action in a hidden-price tree")


def exhaust():
    totals = Counter()
    for q, largest in enumerate((5, 5, 5, 3, 2, 2), 1):
        # R=2 ties the two feedback risks at q=5 and favors a miss at q=6.
        rows = tuple(product((0, 1), repeat=q + 1))
        for top in range(1, largest + 1):
            if q <= 2 and top == 3:
                continue  # Included in the complete small boxes below.
            check(rows, top, totals)
    # Ties on either side of the leader, irrelevant labels, unequal bounds
    # and interior scores. Include every qualifying two- and three-row box.
    spans = tuple(combinations_with_replacement((-1, 0, 1), 2))
    for n in (2, 3):
        for intervals in product(spans, repeat=n):
            lo, hi = zip(*intervals, strict=True)
            _, above, rivals = partition(lo, hi)
            if rivals and not above:
                rows = tuple(product(*(range(a, b + 1) for a, b in intervals)))
                check(rows, 3, totals)
    # An earlier label can win by tying the leader's floor. Later labels
    # can tie its ceiling but lose on index. The second box has two labels
    # unable to challenge even at their ceilings.
    for intervals, top in (
        (((-1, 1), (0, 2), (-1, 2), (0, 1)), 3),
        (((1, 3), (-1, 0), (2, 4), (0, 4), (1, 2)), 2),
    ):
        check(tuple(product(*(range(a, b + 1) for a, b in intervals))), top, totals)
    return totals


if __name__ == "__main__":
    controls()
    counts = exhaust()
    if counts != {"boxes": 65, "inputs": 67276, "hit": 178, "miss": 93}:
        raise ValueError(f"changed feedback coverage {counts}")
    print(
        f"Head price feedback checked {counts['boxes']} boxes, "
        f"{counts['inputs']} score-price inputs and "
        f"{counts['hit'] + counts['miss']} adaptive tree minima"
    )
