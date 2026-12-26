"""Apply the index certificate bound to two different kinds of evidence.

The Qwen logs summarize measured interval searches. Their full integer arrays
require the private inputs. The readout experiment constructs new intervals
around authenticated binary32 scores by hiding 16 low rank bits. Sensitivity
checks vary that width and distinguish first from final prompt positions.
As a negative control, bounds fitted only to unedited final rows predict
the right winners yet fail to enclose any of the other final rows.
Ratios concern all possible completions in each independent box. Neither
experiment measures time or reruns model inference.
"""

import hashlib
import json
import struct
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path
from typing import TYPE_CHECKING, NamedTuple

from head_queries import (
    best,
    check_cost,
    check_instance_cost,
    excess,
    instance_paths,
    instance_ratio,
    partition,
    paths,
)

HERE = Path(__file__).resolve().parent
if TYPE_CHECKING:
    from benchmarks.greedy import STRIDE, VOCAB, require
    from benchmarks.matrix import greedy
    from benchmarks.readout import CASES, read
    from benchmarks.readout_evidence import load
    from tests.inference.qwen import head_cases
else:
    sys.path.insert(0, str(HERE.parents[1] / "benchmarks"))
    from greedy import STRIDE, VOCAB, require
    from matrix import greedy
    from qwen import head_cases
    from readout import CASES, read
    from readout_evidence import load

# Each transcript carries fields absent from the others. Bind the complete
# records before cross-checking their shared fields.
RECORDS = {
    "adaptive": "745ccb89e2bd6b35de94e248455bbb779b9f3024efc75d7d4eafb91c30dcb0d4",
    "projection": "07130d412fb8097879b36f4de0549044f0964d65f03d2beaafa137203bc45ad9",
    "screen": "f067da20c7bac83636b8f462d85ab1bc9cdc8b40cba71a2e41f7961e626f57fb",
    "head-records": "4811395b884e393ff6bd72618b14e2b724079971ec6b60d823e149e697ef855e",
}


def minimum_index(asked, uniform, survivors):
    """Resolve only the cases identifiable from the three recorded counts."""
    require(0 < asked <= uniform <= survivors <= 151936, "inconsistent counts")
    # h is the least maximizer of the lower endpoints. A weak survivor
    # satisfies upper[i] >= lower[h]. If h is alone its index is forced.
    if survivors == 1:
        return 0
    # compare_projection.schedule counts uncertain rows at or above h's
    # lower rank. This is m rivals plus h itself iff h is uncertain.
    # Querying the winner costs at least 'asked' in total. Omitting it
    # requires every rival. Here m >= uniform - 1 >= asked.
    if asked < uniform:
        return asked
    raise ValueError("summary insufficient for the index minimum")


def recorded_partition(h, uniform, seen):
    """Conditional on adaptive.real and compare_projection.schedule.

    The trace is a prefix of decreasing upper rank. When it includes h,
    exactly P precedes h. Its presence also proves that h is uncertain, so
    the uniform count includes h and every rival. The trace can omit Q rows.
    """
    require(h in seen and len(seen) <= uniform, "cannot locate the leader")
    p = seen.index(h)
    return p, uniform - 1 - p


def expected_bounds(p, q, winner, seen, minimum):
    """Bound Index.tuned on the recorded input, averaging only its tree draw.

    The score path includes the lower leader h at seen[p]. There are no
    public scores for the losing rows, so some survey costs remain unknown.
    """
    m, asked = p + q, len(seen)
    require(p < asked <= m + 1 and winner in seen, "incomplete score path")
    if not q:
        # The score tree has zero weight and each survey is optimal.
        return Fraction(minimum), Fraction(minimum)

    # Each survey is sound and probes at most all rivals and h.
    low, high = minimum, m + 1
    if winner in seen[:p]:
        # A P row beats h's floor. Both surveys switch to ordinary score
        # search at the first such row, after exactly the same prefix.
        low = high = asked
    elif not p and asked > 1:
        # The first score is h's. Its realized rank cannot dominate every
        # rival upper, else the score tree would already have stopped.
        # A strong Q row cannot beat h's upper. Survey.scan tests h against
        # the *original* Q ceilings and thus reads the suffix on that branch.
        # All-weak Q costs m. Any strong Q costs m+1, and forces a probe of h.
        low = max(minimum, m) if winner == seen[0] else m + 1

    x, y = m * excess(q), 2 * (p + 1)
    return Fraction(x * asked + y * low, x + y), Fraction(x * asked + y * high, x + y)


def check_summary_bounds():
    # Identical public winner, winning value, counts and probe IDs. A single
    # losing score determines which endpoint of the cost interval is attained.
    lo, hi = (0, 0, 0, 0), (2, 1, 2, 1)
    low, high = expected_bounds(0, 3, 0, (0, 2), 2)
    require((low, high) == (Fraction(15, 7), Fraction(16, 7)), "ambiguous survey cost")
    for middle, expected in enumerate(
        (
            ((0, (1, 2, 3)), (0, (3, 2, 1))),
            ((0, (1, 2, 0, 3)), (0, (3, 2, 0, 1))),
        )
    ):
        p, q, score, left, right = instance_paths(lo, hi, (1, 0, middle, 0))
        require((p, q, score) == (0, 3, (0, (0, 2))), "score path drift")
        require((left, right) == expected, "wrong survey stopping rule")
    # If the score path ends at h, even three rivals need not force three
    # probes. Both first challengers are strong and h wins immediately.
    p, q, score, left, right = instance_paths(lo, hi, (2, 1, 1, 1))
    require(
        (score, left, right) == ((0, (0,)), (0, (1, 0)), (0, (3, 0))),
        "wrong decisive leader",
    )
    low, high = expected_bounds(p, q, 0, score[1], 1)
    require(low <= Fraction(8, 7) <= high, "overcharged decisive leader")


def qwen():
    def events(name, event):
        text = (head_cases.RECORDS / f"{name}.txt").read_text()
        return [line for line in text.splitlines() if line.startswith(event + " ")]

    for name, digest in RECORDS.items():
        raw = (head_cases.RECORDS / f"{name}.txt").read_bytes()
        require(hashlib.sha256(raw).hexdigest() == digest, f"changed {name} transcript")

    records = head_cases.commitments(head_cases.REAL)
    require(len({r[0] for r in records}) == len(records) == 16, "Qwen row coverage")
    totals = Counter()
    classes = Counter()
    improvements = {}
    free = []
    lower = upper = Fraction(0)
    for record, run, refine, screen in zip(
        records,
        events("adaptive", "actual"),
        events("projection", "refine"),
        events("screen", "decision"),
        strict=True,
    ):
        label, w, survivors, _ = record
        # adaptive.real compares this h with max(range(n), key=lo.__getitem__).
        # The counts below do not require recovering h from the private arrays.
        _, a, h, winner, score, uniform, trace = run.split(maxsplit=6)
        _, b, active, count, center, required, *ids = refine.split()
        _, c, _, result, calls, value = screen.split()
        seen = json.loads(trace)
        require(label == a == b == c, "Qwen case order")
        require(w == int(winner) == int(result) and value == score, "exact answer")
        require(survivors == int(active) and count == uniform, "interval counts")
        require(int(calls) == int(center) >= len(seen), "center schedule count")
        require(
            len(seen) == len(set(seen)) == int(required)
            and seen == list(map(int, ids))
            and all(type(i) is int and 0 <= i < 151936 for i in seen)
            and w in seen
            and int(h) in seen,
            "adaptive probe identities",
        )
        index = minimum_index(len(seen), int(uniform), survivors)
        p, q = recorded_partition(int(h), int(uniform), seen)
        low, high = expected_bounds(p, q, w, seen, index)
        lower += low
        upper += high
        classes[p, q] += 1
        ratio = instance_ratio(p, q)
        coarse = instance_ratio(0, p + q)
        if ratio < coarse:
            improvements[label] = ratio, coarse
        if index == 0:
            free.append(label)
        totals.update(
            uniform=int(uniform), center=int(center), score=len(seen), index=index
        )
    require(free == ["sequence-base-1", "sequence-sdpa-1"], "unexpected free decisions")
    require(
        totals == {"uniform": 164, "center": 66, "score": 66, "index": 64},
        "Qwen totals",
    )
    print(
        "Qwen summaries, 16 inputs, 164 uniform score probes, 66 center,"
        " 66 minimum for index and score, 64 minimum for index alone"
    )
    require(
        classes
        == {
            (0, 0): 2,
            (0, 1): 4,
            (0, 5): 1,
            (0, 26): 3,
            (1, 3): 1,
            (1, 11): 1,
            (1, 12): 2,
            (2, 7): 1,
            (2, 8): 1,
        },
        "Qwen interval partitions",
    )
    label = "held-split-3"
    require(
        len(improvements) == 6
        and improvements.get(label) == (Fraction(6, 5), Fraction(16, 13)),
        "Qwen worst-case ratios",
    )
    ratio, coarse = improvements[label]
    print(
        f"Qwen interval summaries, {len(improvements)} sharper worst-case ratios,"
        f" {label} {ratio}, rival-count bound {coarse}"
    )
    require(
        (lower, upper) == (Fraction(13938, 217), Fraction(823756, 12369)),
        "Qwen expected probe bounds",
    )
    print(f"Qwen summaries, tuned policy expected probes between {lower} and {upper}")


def rank(word):
    """AsIf.Ordered.word for finite binary32, identifying both zero signs."""
    mag = word & 0x7FFFFFFF
    require(mag < 0x7F800000, "nonfinite score")
    return 0x7F800001 + (-mag if word >> 31 else mag)


def ranked(row):
    return tuple(map(rank, struct.unpack(f"<{VOCAB}I", row)))


def positions(records):
    """Join by the complete score row. Mask 2 alone emits only the final row."""
    result = {}
    for (text, mask, _, _), run in records.items():
        slots = (i for i in range(2) if mask & (1 << i))
        rows = (run.scores[j : j + STRIDE] for j in range(0, len(run.scores), STRIDE))
        for i, row in zip(slots, rows, strict=True):
            tag = text, i == 1
            require(result.setdefault(row, tag) == tag, "conflicting readout positions")
    return result


def check_positions(tags, winners):
    # Check the mask interpretation independently against disjoint sets of
    # winning tokens. These are properties of the two archived prompts only.
    first = {"[xd": (198,), '."l': (260,)}
    last = {text: ids for text, _, ids in CASES}
    for row, (text, final) in tags.items():
        require(winners[row] in (last if final else first)[text], "wrong row position")


def readout_rows():
    trace, plain = load()  # Checks both stream hashes and use of all 74 table rows.
    tags = positions(read(trace, True))
    stock = positions(read(plain, False))
    require(stock.items() <= tags.items(), "plain and traced readout positions")
    require(
        Counter(tags.values())
        == {("[xd", False): 4, ("[xd", True): 64, ('."l', False): 2, ('."l', True): 4}
        and Counter(stock.values()) == dict.fromkeys(tags.values(), 2),
        "distinct readout positions",
    )
    winners = {row: next(greedy(row)) for row in tags}
    check_positions(tags, winners)
    # Swap positions within one prompt. No score word or marginal count changes.
    bad = stock.copy()
    a, b = (
        next(r for r in stock if stock[r] == ("[xd", final)) for final in (False, True)
    )
    bad[a], bad[b] = bad[b], bad[a]
    try:
        check_positions(bad, winners)
    except ValueError:
        pass
    else:
        raise ValueError("accepted swapped readout positions")
    return tags, stock, winners


def check_stock_envelopes(tags, stock, winners):
    """Test a false enclosure claim independently of the output check.

    Per prompt, take coordinatewise extrema of the two plain final rows.
    The score with the highest ceiling is the only rival of the floor
    leader h. Probe that rival. A value outside h's interval determines
    the index *if* the entire vector satisfies the box. Deliberately skip
    this precondition in the prediction, then audit it on all coordinates.
    """
    for text, h, rival, expected in (
        ("[xd", 77, 28, (62, 60, 6, 938932, 2616, 23591)),
        ('."l', 1764, 23, (2, 0, 0, 34507, 17251, 17256)),
    ):
        final = text, True
        a, b = (ranked(row) for row in stock if stock[row] == final)
        lo = tuple(map(min, a, b))
        hi = tuple(map(max, a, b))
        require(
            partition(lo, hi) == (h, (rival,), ()) and best(hi) == rival,
            "plain final interval ranks",
        )
        violations = []
        top = queried = 0
        for row, tag in tags.items():
            if tag != final:
                continue
            scores = ranked(row)
            probe = scores[rival], -rival
            if probe < (lo[h], -h):
                prediction = h
            elif probe > (hi[h], -h):
                prediction = rival
            else:
                raise ValueError("one probe fails to decide the fitted box")
            require(prediction == best(scores) == winners[row], "stock prediction")
            missed = sum(
                not low <= value <= high
                for low, value, high in zip(lo, scores, hi, strict=True)
            )
            if row in stock:
                require(missed == 0, "plain final outside its own box")
                continue
            require(missed > 0, "unexpected valid transfer of the fitted box")
            violations.append(missed)
            invalid = not lo[rival] <= scores[rival] <= hi[rival]
            queried += invalid
            top += invalid or not lo[h] <= scores[h] <= hi[h]

        n = len(violations)
        require(
            (n, top, queried, sum(violations), min(violations), max(violations))
            == expected,
            "stock interval violations",
        )
        print(
            f"Plain bounds for {text!r}, {n}/{n} other final winners correct,"
            f" 0/{n} vectors enclosed, {sum(violations)}/{n * VOCAB} scores outside,"
            f" {top} rows outside at h or rival, {queried} at the probed rival"
        )


class BucketCosts(NamedTuple):
    rivals: int
    score: int
    index_only: int
    forward: int
    reverse: int


def bucket_costs(scores, winner, bits):
    bucket = max(scores) >> bits
    # Every omitted row is below every member of the top bucket.
    # Preserve the vocabulary order so ties retain their original IDs.
    ids = [i for i, x in enumerate(scores) if x >> bits == bucket]
    require(1 <= len(ids) <= 3, "unexpected top bucket width")
    x = tuple(scores[i] for i in ids)
    w = best(x)
    require(ids[w] == winner, "rank winner")
    lo = (max(2, bucket << bits),) * len(x)
    hi = (min(0xFF000000, ((bucket + 1) << bits) - 1),) * len(x)
    require(all(lo[0] <= z <= hi[0] for z in x), "top ranks outside the bucket")
    # Assign the omitted winner its lowest possible rank and every
    # other unprobed row its highest. Test every subset directly.
    valid = set()
    for mask in range(1 << len(x)):
        seen = tuple(j for j in range(len(x)) if mask >> j & 1)
        worst = [
            x[j] if j in seen else lo[j] if j == w else hi[j] for j in range(len(x))
        ]
        if best(worst) == w:
            valid.add(seen)
    k = min(map(len, valid))
    m, a, b, c = paths(lo, hi, x)
    for result, trace in (a, b, c):
        require(result == w and tuple(sorted(trace)) in valid, "uncertified index")
    exact = {s for s in valid if w in s or lo[w] == hi[w]}
    require(
        tuple(sorted(a[1])) in exact and len(a[1]) == min(map(len, exact)),
        "nonminimal score certificate",
    )
    check_cost(m, a, b, c, k)
    # All top intervals coincide, so h leads at both endpoints. The
    # fixed-box policy and the original three traces must agree.
    p, q, score, forward, reverse = instance_paths(lo, hi, x)
    require((p, q, score, forward, reverse) == (0, m, a, b, c), "bucket partition")
    check_instance_cost(p, q, score, forward, reverse, k)
    return BucketCosts(m, len(a[1]), k, len(b[1]), len(c[1]))


def buckets():
    tags, stock, winners = readout_rows()
    costs = {bits: {} for bits in (12, 15, 16, 17)}
    for row in tags:
        scores = ranked(row)
        for bits, results in costs.items():
            results[row] = bucket_costs(scores, winners[row], bits)
    counts = Counter(costs[16].values())
    ratios = Counter(instance_ratio(0, c.rivals) for c in costs[16].values())
    require(counts == {(0, 1, 0, 0, 0): 6, (1, 2, 2, 2, 2): 68}, "readout totals")
    print(
        "Synthetic 16-bit rank buckets on 74 archived rows, 142 score probes,"
        " 136 index probes, 6 decisions free"
    )
    require(ratios == {1: 6, Fraction(3, 2): 68}, "bucket worst-case ratios")
    print("Synthetic rank intervals, 6 free boxes, 68 with worst-case ratio 3/2")

    finals = {row for row, (_, final) in tags.items() if final}
    plain_finals = finals.intersection(stock)

    def totals(results, rows):
        return (
            sum(results[row].score for row in rows),
            sum(results[row].index_only for row in rows),
            sum(results[row].index_only == 0 for row in rows),
        )

    groups = (tags, finals, plain_finals)
    observed = {bits: tuple(totals(r, g) for g in groups) for bits, r in costs.items()}
    baseline = ((142, 136, 6), (136, 136, 0), (8, 8, 0))
    require(
        observed
        == {
            12: ((110, 72, 38), (104, 72, 32), (7, 6, 1)),
            15: baseline,
            16: baseline,
            17: ((152, 152, 0), (136, 136, 0), (8, 8, 0)),
        },
        "rank sensitivity by position and output mask",
    )
    require(
        Counter(tags[r][0] for r in finals if costs[12][r].index_only == 0)
        == {"[xd": 32},
        "free final decisions by prompt",
    )
    print(
        "At 16 hidden bits all 6 free decisions are first positions,"
        " 0 of 68 final decisions free, 136 score and 136 index probes on finals"
    )
    print(
        "Hidden bits 12/15/16/17, score/index totals 110/72 142/136 142/136 152/152,"
        " free final decisions 32/0/0/0, free plain finals out of 4 are 1/0/0/0"
    )
    check_stock_envelopes(tags, stock, winners)


if __name__ == "__main__":
    check_summary_bounds()
    require(
        rank(0x80000001) + 1 == rank(0x80000000) == rank(0) == rank(1) - 1,
        "rank order across signed zero",
    )
    try:
        minimum_index(1, 1, 2)
    except ValueError:
        pass
    else:
        raise ValueError("accepted an ambiguous summary")
    try:
        recorded_partition(1, 3, [0, 2])
    except ValueError:
        pass
    else:
        raise ValueError("guessed a partition without observing the leader")
    qwen()
    buckets()
