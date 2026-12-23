import random
import unittest

import pairs
from resample import summarize


class ResampleTests(unittest.TestCase):
    def test_equal_to_pairs(self):
        data = random.Random(11)
        for n in (2, 3, 4, 5, 8, 15, 16, 30, 31, 64):
            for ratios in (
                [data.gauss(1, 0.05) for _ in range(n)],
                [data.choice((1.0, 1.5, 2.25)) for _ in range(n)],
            ):
                rows = [
                    {
                        "block": str(i),
                        "baseline_ns": 1e6 * x,
                        "candidate_ns": 1e6,
                        "baseline_hash": "equal",
                        "candidate_hash": "equal",
                    }
                    for i, x in enumerate(ratios)
                ]
                for draws in (1, 39, 400):
                    with self.subTest(n=n, draws=draws):
                        self.assertEqual(
                            summarize(rows, draws=draws),
                            pairs.summarize(rows, draws=draws),
                        )

    def test_rows_are_checked(self):
        row = {"block": "1", "baseline_hash": "a", "candidate_hash": "b"}
        with self.assertRaises(ValueError):
            summarize([row | {"baseline_ns": 1, "candidate_ns": 1}] * 2)
