"""Independent tiny-tree oracle and negative controls for held.json.gz."""

import gzip
import itertools
import json
import unittest
from collections import Counter
from copy import deepcopy
from functools import cache

import joint

ARTIFACT = joint.ROOT / "evidence/held.json.gz"
IDENTITY = "047f85158c1d2b78ed73bc088c56133786202baa1bf66a8206037bee1ee9542f"
EOS = 151645
N = joint.N


def fixture(data=None):
    raw = gzip.decompress(ARTIFACT.read_bytes()) if data is None else data
    if joint.sha(raw) != IDENTITY:
        raise ValueError("changed held-prompt ledger")
    return json.loads(raw)


def tiny(tables, steps):
    """Use four slots per draw. Table entries are lists of tokens, with repetitions."""
    doc = fixture()
    doc["steps"] = steps
    rows = []
    for h, pair in tables.items():
        row = deepcopy(doc["rows"][0])
        row["history"] = list(h)
        counts = []
        for x in pair:
            words = list(Counter(x).items())
            if len(x) != 4 or [i for i, c in words for _ in range(c)] != x:
                raise ValueError("invalid miniature")
            counts.append([[i, c * (N // 4)] for i, c in words])
        row["counts"] = counts
        rows.append(row)
    doc["rows"] = rows
    return doc


def brute(tables, depth):
    """Enumerate strings and solve each conditional matching by all 4! bijections."""

    def walk(path, second, sort=False):
        h = ()
        for j in path:
            # A prefix outside the common support may continue arbitrarily.
            order = tables[h][second] if h in tables else [EOS] * 4
            word = (sorted(order) if sort else order)[j]
            h = (*h, word)
            if word == EOS:
                break
        return h

    @cache
    def optimum(h):
        if len(h) == depth or (h and h[-1] == EOS):
            return 4 ** (depth - len(h))
        a, b = tables[h]
        return max(
            sum(optimum((*h, i)) for i, j in zip(a, variant, strict=True) if i == j)
            for variant in itertools.permutations(b)
        )

    paths = list(itertools.product(range(4), repeat=depth))
    a, b = (Counter(walk(path, side) for path in paths) for side in (0, 1))
    tv = sum((a - b).values())
    same = [sum(walk(p, 0, s) != walk(p, 1, s) for p in paths) for s in (False, True)]
    return (
        depth,
        len(a & b),
        tuple((N // 4) ** depth * x for x in [tv, 4**depth - optimum(()), *same]),
    )


class CheckLedger(unittest.TestCase):
    def test_reference(self):
        doc = fixture()
        self.assertEqual(len(doc["rows"]), 165)
        self.assertEqual(
            joint.traverse(doc)[-1],
            (
                4,
                365,
                (
                    4867267184976735663546176019,
                    6392810801586119517437303626,
                    28234186495443834050122266793,
                    15485046343999571379246143493,
                ),
            ),
        )
        self.assertEqual(
            joint.seeded(joint.indexed(doc), 4, 6),
            [
                (4078063, 14283, 14283),
                (1269448, 518, 518),
                (338395, 432, 432),
                (10333160, 11, 13),
            ],
        )

    def test_damage(self):
        for field, value in [
            ("cache", []),
            ("scores", ["0" * 63] * 2),
            ("history", [False]),
            ("history", [joint.VOCAB]),
            ("history", [999]),
            ("counts", [[[0, N], [0, 0]]] * 2),
            ("counts", [[[0, N - 1]]] * 2),
            ("counts", [[[0, True], [1, N - 1]]] * 2),
            ("counts", [[[joint.VOCAB, N]]] * 2),
        ]:
            doc = fixture()
            doc["rows"][0][field] = value
            with self.assertRaises(ValueError):
                joint.traverse(doc)
        for k, v in [
            ("sources", {}),
            ("plans", ["split", "base"]),
            ("reverse", 0),
            ("ids", [1]),
        ]:
            doc = fixture()
            doc["manifest"][k] = v
            with self.assertRaises(ValueError):
                joint.traverse(doc)
        doc = fixture()
        doc["rows"].append(doc["rows"][-1])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            joint.traverse(doc)
        # These alterations can leave a valid normalized tree. A hash is
        # required to detect a different tree when the scores are absent.
        for variant in range(3):
            doc = fixture()
            row = doc["rows"][0]
            entries = row["counts"][0]
            if variant == 0:
                entries[0][1] += 1
                entries[1][1] -= 1
            elif variant == 1:
                entries.reverse()
            else:
                row["cache"][1][0] = "0" * 64
            joint.traverse(doc)
            with self.assertRaisesRegex(ValueError, "changed held"):
                fixture(json.dumps(doc, sort_keys=True, separators=(",", ":")).encode())

    def test_small(self):
        for root in [
            ([0, 0, 1, 1], [1, 1, 0, 0]),
            ([0, 0, 0, 1], [1, 1, 1, 0]),
            ([EOS, EOS, 0, 1], [1, EOS, 0, 0]),
            ([3, 0, 1, 1], [4, 4, 1, 0]),
        ]:
            trees = {
                (): root,
                (0,): ([0, 0, 0, 1], [0, 1, 1, 1]),
                (1,): ([0, 1, 1, 1], [0, 0, 0, 1]),
                (0, 0): ([0, 0, 2, 3], [8, 8, 8, 8]),
                (1, 0): ([0, 1, 2, 3], [2, 2, 3, 3]),
                (0, 1): ([7, 3, 1, 2], [7, 3, 1, 2]),
                (1, 1): ([EOS, EOS, 1, 2], [1, EOS, EOS, EOS]),
            }
            doc = tiny(trees, 3)
            self.assertEqual(joint.traverse(doc), [brute(trees, n) for n in (1, 2, 3)])
            # In the swapped 50/50 example these branches have zero
            # shared-draw mass but are essential for the string marginals.
            doc["rows"].pop()
            with self.assertRaisesRegex(ValueError, "missing positive"):
                joint.traverse(doc)
        doc = tiny({(): ([EOS] * 4, [EOS] * 4), (EOS,): ([1] * 4, [1] * 4)}, 2)
        with self.assertRaisesRegex(ValueError, "unreachable"):
            joint.traverse(doc)
        doc["rows"][0]["counts"][0].append([2, 0])
        doc["rows"][-1]["history"] = [2]
        with self.assertRaisesRegex(ValueError, "unreachable"):
            joint.traverse(doc)


if __name__ == "__main__":
    unittest.main()
