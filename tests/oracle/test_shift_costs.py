"""Independent small-tree optima and faults in the archived shift plans."""

import unittest
from dataclasses import replace
from itertools import combinations, product

import shift_cases
import shift_costs as costs
import shift_layers as layers
import shift_plans as schedules
import shift_record


def trees(rows):
    """Enumerate every informative tree on three questions, one depth per row."""
    if len(rows) == 1:
        yield {rows[0]: 0}
        return
    for bit in (1, 2, 4):
        no = [r for r in rows if not r & bit]
        yes = [r for r in rows if r & bit]
        if no and yes:
            for a, b in product(trees(no), trees(yes)):
                yield {r: d + 1 for r, d in (a | b).items()}


class TinyFrontiers(unittest.TestCase):
    def test_all_three_question_tables(self):
        # Every nonempty subset of the cube, including singleton, constant
        # and duplicate columns. No tree costs are pruned during enumeration.
        words = (17, 41, 82)
        for n in range(1, 9):
            for rows in combinations(range(8), n):
                all_trees = list(trees(rows))
                for counts in (dict.fromkeys(rows, 1), {r: (r + 1) ** 2 for r in rows}):
                    scores = [
                        (sum(counts[r] * d for r, d in t.items()), max(t.values()))
                        for t in all_trees
                    ]
                    _, points = costs.frontier(words, counts)
                    replies = [f"{r:03b}"[::-1] for r in rows for _ in range(counts[r])]
                    for plan in points:
                        costs.verify(plan, words, replies, plan.depth)
                    for cap in (0, 1, 2, 3, None):
                        valid = (s for s in scores if cap is None or s[1] <= cap)
                        plan = costs.choose(points, cap)
                        self.assertEqual(
                            min(valid, default=None),
                            (plan.total, plan.depth) if plan else None,
                            (counts, cap),
                        )

    def test_multiplicity_changes_the_optimum(self):
        # Isolating 001 in one question leaves a three-row branch.
        words = (1, 2, 3)
        counts = {0: 1, 1: 10, 2: 1, 6: 1}
        _, plans = costs.frontier(words, counts)
        self.assertEqual([(p.depth, p.total) for p in plans], [(2, 26), (3, 18)])
        _, uniform = costs.frontier(words, dict.fromkeys(counts, 1))
        self.assertEqual([(p.depth, p.total) for p in uniform], [(2, 8)])

    def test_malformed_rows(self):
        for counts in ({}, {-1: 1}, {4: 1}, {1: 0}, {1: -1}, {1: True}):
            with self.subTest(counts=counts), self.assertRaises(ValueError):
                costs.frontier((1, 2), counts)
        for words in ((1, 1), (-1, 2), (1 << 32, 2)):
            with self.assertRaisesRegex(ValueError, "question table"):
                costs.frontier(words, {0: 1, 1: 1})


class Channels(unittest.TestCase):
    def test_identical_columns(self):
        # A disjunction of prerequisites after merging the two copies of c.
        masks = (1, 2, 13, 14)
        self.assertEqual(layers.blocks(masks), (1, 2, 12))
        raw, counts = layers.count(masks, (1, 2, 12))
        self.assertEqual((raw, counts), (38, {2: 4, 3: 12}))
        self.assertEqual(layers.price(counts, 3), 44)
        self.assertEqual(layers.price(counts, 2), 56)
        with self.assertRaisesRegex(ValueError, "separates"):
            layers.count(masks, (3, 4, 8))
        with self.assertRaisesRegex(ValueError, "partition"):
            layers.count(masks, (1, 2, 4))
        with self.assertRaisesRegex(ValueError, "two private"):
            layers.count(masks, (1, 2, 4, 8))

    def test_intersecting_masks(self):
        # Distinct columns alone cannot guarantee accessibility.
        masks = (3, 5, 6)
        with self.assertRaisesRegex(ValueError, "two private"):
            layers.count(masks, layers.blocks(masks))
        self.assertEqual(layers.sensitivity(masks), 18)
        # A triple is one co-occurrence class. Learning it costs more
        # than the ordinary sensitivity of its one-question table.
        self.assertEqual(layers.sensitivity((7,)), 6)
        self.assertEqual(layers.count((7,), (7,)), (3, {1: 8}))


class ArchivedPlans(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        _, cls.pilot, cls.full, _, _ = shift_record.read(shift_record.RECORD)
        cls.words, cls.counts = costs.problem(cls.full)
        cls.replies = costs.literal(cls.full, cls.words, cls.counts)
        cls.plans = costs.plans(cls.full)

    def test_call_protocol(self):
        witness = dict(shift_cases.study.positions(self.full))["call"]
        queries = {(entry, f"{word:08x}"): m for (word, entry), (m,) in witness.items()}
        norm = 1 << 101
        pair = norm | (1 << 96)
        policies = [0, pair, norm, pair ^ norm]
        last = []

        def ask(query, indices):
            m = queries[query]
            if m == pair:
                last.extend(indices)
            return bytes((m & policies[i]) == m for i in indices)

        answers, total = shift_cases.calls(self.full, len(policies), ask)
        self.assertEqual(answers, [0, pair, norm, 0])
        self.assertEqual((total, last), (58, [1, 2]))
        for wrong in (b"", b"\x02", b"\x00\x00"):
            with self.assertRaisesRegex(ValueError, "bad single-call"):
                shift_cases.calls(self.full, 1, lambda *_, output=wrong: output)

    def test_scores(self):
        self.assertEqual((len(self.words), len(self.counts)), (21, 900))
        self.assertEqual(len(self.replies), 1 << 15)
        self.assertEqual(set(self.plans), {11, 12, 13, None})
        for cap, expected in ((11, 230400), (12, 227840), (13, 227328), (None, 227328)):
            plan = costs.Plan(expected, cap or 13, self.plans[cap])
            costs.verify(plan, self.words, self.replies, cap)
            self.assertEqual(len(plan.ask), 899)
        self.assertEqual(self.plans[None], self.plans[13])
        self.assertIsNot(self.plans[None], self.plans[13])

    def test_closed_form_plans(self):
        # First compare all hand-written branches against the per-call rows.
        by_mask = schedules.questions(self.full)
        for cap, tree in schedules.plans().items():
            steps = schedules.schedule(tree, by_mask)
            plan = costs.Plan(schedules.SCORES[cap], cap, steps)
            costs.verify(plan, self.words, self.replies, cap)

    def test_adaptive_io(self):
        q = {"": "a", "1": "b", "0": "c"}
        answers = {"a": b"\x01\x00\x01", "b": b"\x00\x01", "c": b"\x01"}
        seen = []

        def ask(word, indices):
            seen.append((word, tuple(indices)))
            return answers[word]

        self.assertEqual(shift_cases.follow(q, 3, ask), ["10", "01", "11"])
        self.assertEqual(seen, [("a", (0, 1, 2)), ("b", (0, 2)), ("c", (1,))])
        for response in (bytes(2), bytes(4), b"\x01\x02\x00"):
            with self.subTest(response=response), self.assertRaises(ValueError):
                shift_cases.follow(q, 3, lambda word, indices, answer=response: answer)

    def test_merged_reply_diagnostics(self):
        questions = {1: "a", 2: "b"}
        q = {"": "a", "1": "b", "0": "b"}
        for path, message in (
            ("1", "truncated"),
            ("10", "wrong pass bit"),
            ("01", "wrong pass bit"),
        ):
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, message):
                schedules.verify([path], [0], q, questions, 11)
        with self.assertRaisesRegex(ValueError, "indistinguishable"):
            schedules.verify(["1", "1"], [0, 2], {"": "a"}, questions, 11)
        with self.assertRaisesRegex(ValueError, "unavailable"):
            schedules.verify(["1"], [0], {"": "f"}, questions, 11)

    def test_wrong_source(self):
        with self.assertRaisesRegex(ValueError, "full input"):
            costs.plans(self.pilot)
        # Hide the sole failure on negative zero in the replay map only.
        key = costs.ENTRY.index("tgammaf"), 0x80000000
        broken = replace(self.full, witnesses=self.full.witnesses | {key: None})
        with self.assertRaisesRegex(ValueError, "query word"):
            costs.literal(broken, self.words, self.counts)

    def test_wrong_frequency_or_word(self):
        # Preserve the total and every class. Transfer one assignment.
        changed = self.counts.copy()
        changed[max(changed, key=changed.__getitem__)] -= 1
        changed[min(changed, key=changed.__getitem__)] += 1
        with self.assertRaisesRegex(ValueError, "frequencies"):
            costs.literal(self.full, self.words, changed)
        missing = tuple(w for w in self.words if w != 0x80000000)
        with self.assertRaisesRegex(ValueError, "query word"):
            costs.literal(self.full, missing, self.counts)

    def test_corrupt_tree(self):
        tree = self.plans[11]
        truncated = tree.copy()
        del truncated[max(tree, key=len)]
        swapped = {
            path.translate(str.maketrans("01", "10")): w for path, w in tree.items()
        }
        for ask, error in (
            (tree | {"": "deadbeef"}, "unwitnessed"),
            (tree | {"0" * 12: tree[""]}, "unused"),
            (truncated, "ambiguous"),
            (swapped, "ambiguous"),
        ):
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                costs.verify(costs.Plan(230400, 11, ask), self.words, self.replies, 11)

    def test_wrong_claim(self):
        for total, depth, cap, error in (
            (230400, 11, 10, "depth limit"),
            (230399, 11, 11, "wrong total"),
            (230400, 10, 11, "wrong total"),
        ):
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                plan = costs.Plan(total, depth, self.plans[11])
                costs.verify(plan, self.words, self.replies, cap)


if __name__ == "__main__":
    unittest.main()
