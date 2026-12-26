"""Schedules for the three sharp depth caps, independent of the subset search.

Each node holds a conjunction of site numbers. Its children specify the
next question on failure and on success. The terminal value is the path
itself. shift_questions.py asks Lean to compare all these choices with
the proved strategies after erasing their (richer) terminal values.
"""

from __future__ import annotations

from dataclasses import dataclass

import shift_decisions
import shift_tests
from scalar_words import require

SCORES = {11: 230400, 12: 227840, 13: 227328}


@dataclass(frozen=True)
class Node:
    sites: tuple[int, ...]
    fail: Node | None
    passed: Node | None

    @property
    def mask(self):
        return sum(1 << i for i in self.sites)


def both(sites, child):
    return Node(sites, child, child)


def suffix(balance):
    ends = both((87,), both((124,), None))
    window = (85, 96, 101)
    trig = (10, 85, 96, 101)
    odd = both((10, 37, 85, 96, 101), ends)
    if balance:
        branch = Node(trig, both(window, ends), odd)
    else:
        branch = Node(window, ends, Node(trig, ends, odd))
    return both((11, 85, 101), branch)


def first(balance, then):
    def flags(normal):
        child = then(True, normal)
        return both((43, 88), both((43, 149), both((43, 160, 171), child)))

    stopped = then(False, False)
    negative = both((43, 90, 153), flags(True))
    if balance:
        return Node((43, 90), Node((43,), stopped, flags(False)), negative)
    return Node((43,), stopped, Node((43, 90), flags(False), negative))


def plans():
    end = both((87,), both((124,), None))
    gate = (85, 101)
    return {
        11: Node(
            gate,
            first(False, lambda _c, _n: end),
            first(True, lambda cube, _n: suffix(cube)),
        ),
        12: first(False, lambda _c, normal: Node(gate, end, suffix(normal))),
        13: first(False, lambda _c, _n: Node(gate, end, suffix(False))),
    }


def questions(full):
    """Use the least actual input word for each observed question."""
    by_mask = {}
    for word, (mask,) in sorted(
        dict(shift_tests.positions(full))["conjunction"].items()
    ):
        by_mask.setdefault(mask, f"{word:08x}")
    return by_mask


def schedule(node, by_mask):
    """A program indexed only by the answers already received."""
    steps = {}

    def visit(current, history):
        if current is not None:
            steps[history] = by_mask[current.mask]
            visit(current.fail, history + "0")
            visit(current.passed, history + "1")

    visit(node, "")
    return steps


def verify(replies, policies, steps, by_mask, depth):
    """After execution, match each path and the resulting partition to the census."""
    lookup = {word: mask for mask, word in by_mask.items()}
    seen, inverse, reached = {}, {}, set()
    total = longest = 0
    for path, signed in zip(replies, policies, strict=True):
        require(path not in steps and len(path) <= depth, "truncated or overlong path")
        for k, answer in enumerate(path):
            previous = path[:k]
            word = steps.get(previous)
            require(word in lookup, "unavailable question")
            expected = "0" if signed & lookup[word] else "1"
            require(answer == expected, f"wrong pass bit at {word} after {previous!r}")
            reached.add(previous)
        state = shift_decisions.answers(by_mask, ~signed)
        require(seen.setdefault(path, state) == state, "indistinguishable replies")
        require(inverse.setdefault(state, path) == path, "excess disclosure")
        total += len(path)
        longest = max(longest, len(path))
    require(reached == steps.keys() and len(seen) == len(steps) + 1, "unused branch")
    require(longest == depth and total == SCORES[depth], "wrong adaptive cost")
    return total, len(seen)
