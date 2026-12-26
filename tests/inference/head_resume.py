"""Check index-only early exits and resumed searches on integer interval boxes.

Compute the full traces from the winning rank and the original endpoints.
Independently compare with an adaptive simulator which sees only queried
scores. On smaller boxes test Pareto efficiency against the cost vectors
of all undominated decision trees, including their possible mixtures.
Finally bound the expected probe total from public Qwen summaries.
"""

import hashlib
import json
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, islice, product


def resume_paths(lo, hi, scores):
    """Return p, q and three (winner, trace) pairs for the transformed trees."""
    h, w = lo.index(max(lo)), scores.index(max(scores))
    floor, peak, win = (lo[h], -h), (hi[h], -h), (scores[w], -w)
    upper = [(v, -i) for i, v in enumerate(hi)]
    order = sorted(range(len(lo)), key=upper.__getitem__, reverse=True)
    above = tuple(i for i in order if upper[i] > peak)
    middle = tuple(i for i, top in enumerate(upper) if floor < top < peak)
    needed = tuple(i for i in order if lo[i] < hi[i] and upper[i] >= win)

    def route(rows):
        # Collapsing a prefix removes exactly those probes from score search.
        for stop, i in enumerate(rows, 1):
            if (scores[i], -i) > floor:
                prefix = rows[:stop]
                return w, prefix + tuple(j for j in needed if j not in prefix)
        return h, rows

    forward = route(above + middle)
    reverse = route(above + middle[::-1])
    # With no middle rivals, weak higher rivals can settle even an uncertain
    # leader's index for free after the last such rival has been read.
    score = (w, needed) if middle else forward
    return len(above), len(middle), score, forward, reverse


def saving_limit(q, r):
    """Maximum saving across opposite surveys on the same input.

    The score path includes r of the q middle labels. Savings require weak
    higher rivals and a strong middle reply. On that branch r=0 means the
    earlier survey already stops upon reading h. Otherwise savings can only
    come from the q-r omitted labels. When 0<r<q the two starts are distinct,
    so at least 2-r omitted labels are read anyway.
    """
    if not r or r == q:
        return 0
    return 2 * (q - r) - max(2 - r, 0)


def compare(lo, hi, scores, totals):
    from head_queries import instance_paths, partition
    from head_survey import survey

    h, above, middle = partition(lo, hi)
    p, q, *old = instance_paths(lo, hi, scores)
    left = survey(lo, hi, scores, h, above, middle)
    right = survey(lo, hi, scores, h, above, middle[::-1])
    expected = p, q, old[0] if q else left, left, right
    result = resume_paths(lo, hi, scores)
    if result != expected:
        raise ValueError(f"wrong resumed trace on {lo, hi, scores}: {result}")
    costs = []
    for j, ((winner, before), (w, after)) in enumerate(
        zip(old, result[2:], strict=True)
    ):
        if (
            w != winner
            or len(set(after)) != len(after)
            or not set(after) <= set(before)
        ):
            raise ValueError(f"probe set regression on {lo, hi, scores}")
        saved = len(before) - len(after)
        if not j and saved and (q or before != after + (h,)):
            raise ValueError("score branch dropped more than a zero-weight leader")
        totals["surveys" if j else "scores"] += int(saved > 0)
        totals["saved"] += saved
        costs.append(len(after))
    pair_saved = len(old[1][1]) + len(old[2][1]) - sum(costs[1:])
    r = len(set(middle).intersection(old[0][1]))
    if pair_saved > saving_limit(q, r):
        raise ValueError(f"excessive saving on {lo, hi, scores}")
    return tuple(costs)


def check_face(rows, costs, totals):
    """Rule out strict domination of any mixture of the three candidates.

    The competing mixture must match or beat the *same* candidate mixture
    on every row. Tight sums on low, singleton and pair inputs force equality
    on every summand. The surviving trees then have fixed orientation masses
    and no cheaper continuation. This tests all weights without sampling.
    """
    from head_frontier import profiles
    from head_queries import partition

    lo, hi = rows[0], rows[-1]
    h, above, middle = partition(lo, hi)
    q, m = len(middle), len(above) + len(middle)
    trees = profiles(rows)
    totals["profiles"] += len(trees)
    if not set(zip(*costs, strict=True)) <= set(trees):
        raise ValueError(f"dominated or invalid candidate in {lo, hi}")
    if not q:
        if len(trees) != 1:
            raise ValueError("no universally optimal tree without middle rivals")
        return

    # Each input shares its prefix through the first strong rival or h with
    # this all-weak assignment. A tree may depend on the actual weak answers.
    ids = {x: i for i, x in enumerate(rows)}
    groups = defaultdict(list)
    for i, x in enumerate(rows):
        weak = tuple(lo[j] if (v, -j) > (lo[h], -h) else v for j, v in enumerate(x))
        groups[weak].append(i)

    def high(weak, *labels):
        x = list(weak)
        x[h] = hi[h]
        for j in labels:
            x[j] = hi[j]
        return ids[tuple(x)]

    for weak, inputs in groups.items():
        low = ids[weak]
        singles = [high(weak, j) for j in middle]
        pairs = {
            (i, j): high(weak, middle[i], middle[j])
            for i, j in combinations(range(q), 2)
        }
        base = len(above) + 1
        if costs[low] != (m + 1, m, m):
            raise ValueError("wrong all-weak anchor")
        for i, k in enumerate(singles):
            if costs[k] != (base, base + i + 1, base + q - i):
                raise ValueError("wrong singleton position")
        for (i, j), k in pairs.items():
            if costs[k] != (base, base + i + 1, base + q - j):
                raise ValueError("wrong pair minimum")
        totals["contexts"] += 1
        for tree in trees:
            # A tree skipping h on low must probe every rival. On a high it
            # must also read h and P, plus the Q prefix through the first hit.
            # The sums of positions and of pairwise minima are order-invariant.
            avoid = m + 1 - tree[low]
            pos = [tree[i] - base for i in singles]
            first = {pair: tree[k] - base for pair, k in pairs.items()}
            slack = (
                sum(pos) - avoid * q * (q + 1) // 2,
                sum(first.values()) - avoid * (q - 1) * q * (q + 1) // 6,
            )
            if min(slack) < 0:
                raise ValueError("violated singleton or pair lower bound")
            if any(slack):
                continue
            # |a-b| = a+b-2*min(a,b). Every adjacent pair must stay adjacent.
            # This leaves only forward and reverse. Low cost and the position
            # of the first label determine their masses (identical if q=1).
            distances = [
                pos[i] + pos[i + 1] - 2 * first[i, i + 1] for i in range(q - 1)
            ]
            if any(d < avoid for d in distances):
                raise ValueError("violated adjacency bound")
            if any(d > avoid for d in distances):
                continue
            role = {(0, 0): 0, (1, 1): 1, (1, q): 2}.get((avoid, pos[0]))
            if role is None or any(tree[i] < costs[i][role] for i in inputs):
                raise ValueError(f"unmatched continuation on {lo, hi, weak}")


def endpoint(h, winner, value, seed, seen, p, q, scenario):
    """Realize one bound in abstract integer intervals, preserving visible IDs.

    Skip labels with fixed scores below the floor. Compress the remaining
    labels in increasing order to preserve tie priority. No attempt is made
    to recover the hidden interval arrays or satisfy their hash commitments.
    """
    from head_queries import instance_paths

    inside = seen[p + 1 :]
    t = q - len(inside)
    # When possible put the unobserved rivals between two observed middle
    # labels. Both orders can then start with a needed strong rival.
    start = min(inside) if len(inside) > 1 else max(seen)
    hidden = list(islice((i for i in range(start + 1, 151936) if i not in seen), t))
    labels = sorted(seen + hidden)
    strong = set()
    if scenario == "high" and 0 < t < 3:
        strong.add(hidden[0])
    if scenario == "low" and (p or t > 1):
        strong.update(labels)
    if scenario == "saving":
        # Keep P weak when h wins. A strong P would make both versions
        # follow the same score path even if that path is short.
        strong.update(inside + hidden)
    # Keep every observed upper above the exact winning score and every
    # unseen one below it. Choose lower endpoints to retain the center seed.
    floor = value - 2
    lo = [floor if i == h else floor - (1 if i == seed else 100) for i in labels]
    ceilings = {i: value + 4 * (len(seen) - j) for j, i in enumerate(seen)}
    hi = [ceilings.get(i, value - 1) for i in labels]
    x = [floor if i == h else floor + (1 if i in strong else -1) for i in labels]
    x[labels.index(winner)] = value
    if not all(
        a <= v <= b and a < b and b >= floor for a, v, b in zip(lo, x, hi, strict=True)
    ):
        raise ValueError("invalid abstract interval")
    # Recompute the center-first order of compare_projection.schedule.
    j = max(range(len(labels)), key=lambda k: lo[k] + hi[k])
    best, calls = (x[j], -j), 1
    for i, top in enumerate(hi):
        if i != j and (top, -i) > best:
            best = max(best, (x[i], -i))
            calls += 1
    _, _, (w, path), old_left, old_right = instance_paths(lo, hi, x)
    a, b, score, left, right = resume_paths(lo, hi, x)
    if (
        (a, b, labels[lo.index(max(lo))], labels[w], labels[j])
        != (p, q, h, winner, seed)
        or [labels[i] for i in path] != seen
        or calls != len(seen)
        or best != (value, -w)
        or (score[0], left[0], right[0]) != (w, w, w)
        or len(score[1]) != (len(seen) if p + q else 0)
    ):
        raise ValueError("abstract endpoint changes the public summary")
    pair = len(left[1]) + len(right[1])
    return pair, len(old_left[1]) + len(old_right[1]) - pair


def qwen():
    """Bound the revised mixture conditional on adaptive.real and schedule.

    These are separate abstract inputs for each record. Only the summaries
    are public. Exact expected work on the original arrays remains unknown.
    """
    from head_queries import excess
    from head_query_records import (
        RECORDS,
        head_cases,
        minimum_index,
        recorded_partition,
    )

    def events(name, kind):
        lines = (head_cases.RECORDS / f"{name}.txt").read_text().splitlines()
        return [line for line in lines if line.startswith(kind + " ")]

    for name, digest in RECORDS.items():
        raw = (head_cases.RECORDS / f"{name}.txt").read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"changed {name} transcript")
    records = head_cases.commitments(head_cases.REAL)
    low = high = saving = Fraction(0)
    deterministic = 0
    for record, run, decision in zip(
        records, events("adaptive", "actual"), events("screen", "decision"), strict=True
    ):
        label, winner, survivors, _ = record
        _, a, leader, w, value, uniform, trace = run.split(maxsplit=6)
        _, b, seed, result, calls, score = decision.split()
        h, seen = int(leader), json.loads(trace)
        k = minimum_index(len(seen), int(uniform), survivors)
        p, q = recorded_partition(h, int(uniform), seen)
        if (
            not (label == a == b and winner == int(w) == int(result) and score == value)
            or not (len(seen) == int(calls) == len(set(seen)))
            or survivors != p + q + 1
            or winner not in seen[: p + 1]
            or (not q and p)
            or (len(seen) if p + q else 0) != k
        ):
            raise ValueError(f"outside the archived regime on {label}")
        # On these inputs the only q=0 boxes have no rivals at all. The
        # transformed score branch therefore saves just the two free calls.
        deterministic += len(seen) if p + q else 0
        lower = upper = cap = 0
        if q and winner == h:
            # Of q middle rivals r occur on the score path and t do not.
            # All weak gives 2(t-1) extra probes. A strong middle gives
            # at most t+1 because opposite prefixes overlap in at most one
            # row. With p=0 and q>1 their different starting rows include
            # at least 2-r unneeded ones. For q=1 the weak cost is exact.
            r = len(seen) - p - 1
            t = q - r
            lower = 0 if p else min(2 * (t - 1), max(2 - r, 0))
            upper = excess(t)
            cap = saving_limit(q, r)
        gains = []
        for scenario, extra in (("low", lower), ("high", upper), ("saving", None)):
            pair, gain = endpoint(
                h, winner, int(value), int(seed), seen, p, q, scenario
            )
            if extra is not None and pair != 2 * k + extra:
                raise ValueError(f"unattained abstract endpoint on {label}")
            gains.append(gain)
        if (min(gains), max(gains)) != (0, cap):
            raise ValueError(f"unattained same-input saving on {label}")
        scale = Fraction(p + 1, (p + q) * excess(q) + 2 * (p + 1))
        low += k + scale * lower
        high += k + scale * upper
        saving += scale * cap
    if (len(records), deterministic, low, high, saving) != (
        16,
        64,
        Fraction(2689, 42),
        Fraction(274153, 4123),
        Fraction(6782, 12369),
    ):
        raise ValueError("changed conditional Qwen bounds")
    print(
        f"Qwen summaries, {len(records)} inputs, {deterministic} probes with"
        " free decisions then descending upper rank,"
        f" resumed mixture expected probes between {low} and {high}"
    )
    print(
        "Qwen summaries, expected saving over the earlier tuned mixture"
        f" on the same inputs between 0 and {saving} probes in total"
    )


def controls():
    from head_queries import instance_paths

    lo, hi = (0, 0, 0), (1, 1, 1)
    # The last upper endpoint numerically ties the winner, but loses by index.
    # The reverse scan must retain the weak answer it has already observed.
    if resume_paths(lo, hi, (0, 1, 0))[3:] != ((1, (1, 0)), (1, (2, 1, 0))):
        raise ValueError("stale suffix or repeated weak probe")
    if resume_paths((0,), (1,), (1,))[2] != (0, ()):
        raise ValueError("unchallenged leader queried for its score")
    # Attain each limit. All middle rivals are strong. Put the r needed
    # labels at the two ends if possible. In particular r=0 gives no
    # saving even for large q, a case absent from the public summaries.
    for q in range(6):
        for r in range(q + 1):
            needed = set(range(1, r + 1))
            if r > 1:
                needed.remove(r)
                needed.add(q)
            lower = (0,) * (q + 1)
            upper = (3,) + tuple(3 if i in needed else 1 for i in range(1, q + 1))
            scores = (2,) + (1,) * q
            _, _, a, left, right = instance_paths(lower, upper, scores)
            _, _, _, new_left, new_right = resume_paths(lower, upper, scores)
            gain = len(left[1]) + len(right[1]) - len(new_left[1]) - len(new_right[1])
            if len(a[1]) != r + 1 or gain != saving_limit(q, r):
                raise ValueError(f"unattained pair saving at {q, r}")

    # Substituting the former survey preserves soundness but loses the
    # undominated cost-vector property. Reject it even under python -O.
    rows = tuple(product(range(2), repeat=3))
    old = [tuple(len(path) for _, path in instance_paths(lo, hi, x)[2:]) for x in rows]
    try:
        check_face(rows, old, Counter())
    except ValueError as exc:
        if "dominated or invalid candidate" not in str(exc):
            raise
    else:
        raise ValueError("accepted the former survey as undominated")


def main():
    controls()
    totals = Counter()
    intervals = tuple(combinations_with_replacement((-1, 0, 1), 2))
    splits = {((-1, 0),) + ((-1, 1),) * p + ((-1, 0),) * (4 - p) for p in range(5)}
    for n in range(1, 6):
        for box in product(intervals, repeat=n):
            rows = tuple(product(*(range(a, b + 1) for a, b in box)))
            costs = [compare(rows[0], rows[-1], x, totals) for x in rows]
            totals.update(boxes=1, inputs=len(rows))
            if n < 5 or box in splits:
                check_face(rows, costs, totals)
    if totals != {
        "boxes": 9330,
        "inputs": 111110,
        "scores": 1379,
        "surveys": 9944,
        "saved": 15275,
        "contexts": 580,
        "profiles": 2624,
    }:
        raise ValueError(f"changed resume coverage {totals}")
    print(
        "Head resume checked 9330 boxes, 111110 inputs, 1379 shorter zero-weight score paths,"
        " 9944 shorter surveys, 2624 undominated vectors and 580 weak contexts"
    )
    qwen()


if __name__ == "__main__":
    main()
