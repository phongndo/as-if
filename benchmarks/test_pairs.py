import unittest

from pairs import summarize


class PairedTimingTests(unittest.TestCase):
    def setUp(self):
        self.rows = [
            {
                "block": str(i),
                "baseline_ns": 2 * i,
                "candidate_ns": i,
                "baseline_hash": "equal",
                "candidate_hash": "equal",
            }
            for i in range(1, 6)
        ]

    def test_direction_and_interval(self):
        summary = summarize(self.rows, draws=100)
        self.assertEqual(summary["median_speedup"], 2)
        self.assertEqual(summary["bootstrap_95"], [2, 2])

    def test_reject_invalid_evidence(self):
        for change in (
            {"block": "2"},
            {"candidate_hash": "changed"},
            {"baseline_ns": float("nan")},
            {"candidate_ns": 0},
        ):
            with self.subTest(change=change), self.assertRaises(ValueError):
                summarize([self.rows[0] | change, *self.rows[1:]], draws=100)
