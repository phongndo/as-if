"""Pointwise optimal identification with one bit per entry on a common word.

Use the C compare protocol. A set policy bit selects the signed restriction
and a set answer bit means refusal. The controller gets only the first
seven vectors. The checker gets the policy afterwards to audit the answers
and to certify a matching lower bound on that particular path.
"""

import shift_decisions as decision
import shift_record
import shift_tests
from scalar_words import ENTRY, require

PREFIX = (
    "00800000",
    "80200001",
    "80800000",
    "a0800000",
    "80000000",
    "4b000001",
    "4700012b",
)
EXTRA = "4c000000"
WIDTH = (len(ENTRY) + 7) // 8
STRIDE = len(PREFIX) * WIDTH
FORCED = (149, 88, 153, 160, 87, 37, 124)
TRIG10, TRIG11 = 1 << 10, 1 << 11
WINDOW, NORM = 1 << 96, 1 << 101


def follow(first: bytes, count: int) -> list[int]:
    """Return the row indices, in order, that still need EXTRA."""
    require(len(first) == count * STRIDE, "wrong prefix length")
    # At this word sinf tests 10 alone and j0f tests the pair 96,101.
    # Passing both reveals 101 and lets 4700012b's sinf bit reveal 11.
    offset = WIDTH * PREFIX.index("4b000001")
    gates = (1 << ENTRY.index("sinf")) | (1 << ENTRY.index("j0f"))
    return [
        i
        for i, start in enumerate(range(offset, len(first), STRIDE))
        if int.from_bytes(first[start : start + WIDTH], "little") & gates
    ]


def packing(signed, answers, columns):
    """Each competitor forces a question on which its answer differs.

    One bit of a column denotes one entire joint row of the census. The
    union for the changed masks is exactly the set of distinguishing rows,
    since each mask in a row has its own entry. Disjoint sets force separate
    questions even for a strategy that adapts to all previous answers.
    """

    def distinguishing(other):
        changes = answers[signed] ^ answers[other]
        rows = 0
        while changes:
            i = changes.bit_length() - 1
            rows |= columns[i]
            changes ^= 1 << i
        return rows

    used = 0
    for site in FORCED:
        rows = distinguishing(signed ^ (1 << site))
        require(rows and not rows & used, "invalid seven-way packing")
        used |= rows
    extra = []
    if signed & TRIG10:
        # The 10,11 pair still refuses when 11 changes.
        extra.append(distinguishing(signed ^ TRIG11))
    if signed & (WINDOW | NORM):
        # Toggle 101 but preserve refusal of the pair, even when 101 was
        # the sole cause. That case needs a second change at 96.
        extra.append(distinguishing((signed ^ NORM) | WINDOW))
    for rows in extra:
        require(rows and not rows & used, "invalid eighth obligation")
    if len(extra) == 2:
        require(extra[0] & extra[1], "unexpected ninth disjoint obligation")
    return len(FORCED) + bool(extra)


def verify(full, policies, first: bytes, last: bytes) -> tuple[int, int, int]:
    """Check the two compare outputs and return questions, classes and short paths."""
    require(
        sum(p.count for p in full.batches.values()) == 1 << 32,
        "expected all input words",
    )
    vectors = dict(shift_tests.positions(full))["vector"]
    columns = {}
    for i, row in enumerate(vectors.values()):
        for mask in row:
            columns[mask] = columns.get(mask, 0) | (1 << i)
    active = shift_tests.g.union(columns)
    signed = [s & active for s in policies]
    require(
        len(set(signed)) == len(signed) == (1 << active.bit_count()) == 32768,
        "missing or repeated active assignment",
    )
    # A pass bit for each distinct entry mask identifies the entire vector
    # function. Include every archived question when proving necessity.
    answers = {s: decision.answers(columns, active ^ s) for s in signed}
    supports = tuple(columns.values())
    rows = {f"{p.first:08x}": row for row, p in full.batches.items()}

    def layout(words):
        return [
            (1 << (k * WIDTH * 8 + entry), trace.bad)
            for k, word in enumerate(words)
            for entry, trace in rows[word]
        ]

    short = layout(PREFIX)
    long = layout((*PREFIX, EXTRA))
    pending = set(follow(first, len(signed)))
    require(len(last) == len(pending) * WIDTH, "wrong continuation length")
    leaves, inverse = {}, {}
    total = cursor = 0
    for i, s in enumerate(signed):
        path = first[i * STRIDE : (i + 1) * STRIDE]
        if i in pending:
            path += last[cursor : cursor + WIDTH]
            cursor += WIDTH
        tests = long if i in pending else short
        expected = sum(bit for bit, mask in tests if s & mask)
        require(int.from_bytes(path, "little") == expected, "incorrect refusal vector")
        result = answers[s]
        require(leaves.setdefault(path, result) == result, "ambiguous vector leaf")
        require(inverse.setdefault(result, path) == path, "extra disclosure")
        cost = len(path) // WIDTH
        require(cost == packing(s, answers, supports), "path misses pointwise bound")
        total += cost
    score = total, len(leaves), len(signed) - len(pending)
    require(score == (258048, 24576, 4096), "changed vector optimum")
    return score


def simulate(full, words, policies):
    """Generate compare-format bytes independently from the replay witnesses."""
    tests = [
        [
            (1 << e, t.negative | t.overflow)
            for e in range(len(ENTRY))
            if (t := full.witnesses[e, int(word, 16)]) is not None
        ]
        for word in words
    ]
    return b"".join(
        sum(bit for bit, mask in row if mask & s).to_bytes(WIDTH, "little")
        for s in policies
        for row in tests
    )


def controls(full):
    # Stopping on either failure can merge different behaviors. For the
    # second pair, flipping 101 alone loses the required prefix collision.
    for a, b in [(TRIG10, TRIG10 | TRIG11), (NORM, WINDOW)]:
        first = simulate(full, PREFIX, [a, b])
        last = simulate(full, [EXTRA], [a, b])
        require(
            first[:STRIDE] == first[STRIDE:]
            and last[:WIDTH] != last[WIDTH:]
            and follow(first, 2) == [0, 1],
            "missed a necessary continuation",
        )
    # An unrelated refusal, or a failure of the joint 10,11 test alone,
    # must not force the eighth word.
    first = simulate(full, PREFIX, [0, TRIG11, 1 << 85])
    require(
        not follow(first, 3) and first[:STRIDE] != simulate(full, PREFIX, [NORM]),
        "wrong continuation rule",
    )


def main():
    full = shift_record.read(shift_record.RECORD)[2]
    controls(full)
    active = shift_tests.g.union(t.bad for _, t in full.entries)
    policies = list(decision.subsets(active))
    first = simulate(full, PREFIX, policies)
    last = simulate(full, [EXTRA], [policies[i] for i in follow(first, len(policies))])
    total, classes, short = verify(full, policies, first, last)
    print(
        f"Shift vector optimum policies={len(policies)} replies={classes} "
        f"seven={short} eight={len(policies) - short} questions={total}"
    )


if __name__ == "__main__":
    main()
