"""Certificates for the adaptive cost of a single verdict per word.

The groups below are a proposed decomposition. Check it on the complete
reply table, including the questions that mention a switch as well as a
group. Only questions available on actual inputs may appear in a tree.
"""

from functools import cache
from itertools import product

from scalar_words import require

GROUPS = ((43, 88, 90, 149, 153, 160, 171), (10, 11, 37, 85, 96, 101))
SWITCHES = (87, 124)


def subsets(mask):
    """All assignments to the selected bits, starting with the empty one."""
    state = 0
    while True:
        yield state
        state = (state - mask) & mask
        if not state:
            break


def answers(masks, waived):
    return sum(1 << i for i, m in enumerate(masks) if m & ~waived == 0)


def strategy(states, columns, depth):
    """Index inputs by the previous answers, with 0 for fail and 1 for pass."""

    @cache
    def branch(left, budget):
        if len(left) < 2:
            return {}
        if len(left) > 1 << budget:
            return None
        for i, word in enumerate(columns):
            yes = frozenset(s for s in left if s & (1 << i))
            no = left - yes
            if not yes or not no:
                continue
            a = branch(no, budget - 1)
            if a is None:
                continue
            b = branch(yes, budget - 1)
            if b is not None:
                return {
                    "": f"{word:08x}",
                    **{"0" + path: x for path, x in a.items()},
                    **{"1" + path: x for path, x in b.items()},
                }
        return None

    path = branch(frozenset(states), depth)
    require(path is not None, "no strategy within proposed depth")
    return path


def execute(tree, masks, waived):
    trace = ""
    while trace in tree:
        query = masks[int(tree[trace], 16)]
        trace += "0" if query & ~waived else "1"
    return trace


def solve(words, active):
    """Return an attainable sum of local bit budgets, with separate switches."""
    questions = {}
    for word, (mask,) in sorted(words.items()):
        if mask:
            questions.setdefault(mask, word)
    groups = [sum(1 << i for i in group) for group in GROUPS]
    switches = sum(1 << i for i in SWITCHES)
    require(
        groups[0] | groups[1] | switches == active
        and active.bit_count() == sum(map(len, GROUPS)) + len(SWITCHES)
        and all(1 << i in questions for i in SWITCHES),
        "not a partition with individually testable switches",
    )
    # No query can split both groups unless it depends on a switch.
    for mask in questions:
        require(
            not (mask & groups[0] and mask & groups[1]) or mask & switches,
            "a query mixes the two factors without a switch",
        )
    pure = [[m for m in questions if not m & ~group] for group in groups]
    classes = [
        {answers(local, w) for w in subsets(group)}
        for local, group in zip(pure, groups, strict=True)
    ]
    # Every local answer tuple is possible. A question involving a switch
    # could in principle distinguish still more states. Check both directions.
    promised = set(product(*classes, subsets(switches)))
    seen, inverse = {}, {}
    for w in subsets(active):
        key = (*[answers(m, w) for m in pure], w & switches)
        reply = answers(questions, w)
        require(seen.setdefault(key, reply) == reply, "hidden distinction")
        require(inverse.setdefault(reply, key) == key, "ambiguous tuple")
    require(set(seen) == promised, "unrealizable product")
    depth = [(len(s) - 1).bit_length() for s in classes]
    trees = [
        strategy(s, [questions[m] for m in local], d)
        for s, local, d in zip(classes, pure, depth, strict=True)
    ]
    by_word = {x: m for m, x in questions.items()}
    for group, local, tree, budget in zip(groups, pure, trees, depth, strict=True):
        leaves = {}
        for w in subsets(group):
            path = execute(tree, by_word, w)
            state = answers(local, w)
            require(
                len(path) <= budget and leaves.setdefault(path, state) == state,
                "bad local strategy",
            )
        require(len(tree) == len(leaves) - 1, "redundant question")
    return {
        "states": len(promised),
        "depth": sum(depth) + len(SWITCHES),
        "switches": {str(i): f"{questions[1 << i]:08x}" for i in SWITCHES},
        "factors": [
            {"sites": sites, "states": len(s), "depth": d, "ask": tree}
            for sites, s, d, tree in zip(GROUPS, classes, depth, trees, strict=True)
        ],
    }
