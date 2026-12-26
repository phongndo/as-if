"""Controls for apparent wins with unreliable absolute durations."""

import unittest
from types import SimpleNamespace

from batch_stats import comparison, duration


def blocks(a, b, late=100):
    return [
        {
            "a": str(a if i < 20 else a * late // 100),
            "b": str(b if i < 20 else b * late // 100),
        }
        for i in range(30)
    ]


def decision(rows):
    a, b = (duration(rows, arm, 2, 500_000) for arm in ("a", "b"))
    item = SimpleNamespace(
        ratio=1.2,
        low=1.2,
        high=1.2,
        losses=0,
        ties=0,
        first_ten=1.2,
        last_ten=1.2,
        baseline_first=1.2,
        candidate_first=1.2,
        baseline_short=a.short,
        candidate_short=b.short,
        baseline_drift=a.drift,
        candidate_drift=b.drift,
        baseline_below_goal=a.below_goal,
        candidate_below_goal=b.below_goal,
        baseline_ns_per_call=a.first_ns_per_call,
        candidate_ns_per_call=b.first_ns_per_call,
    )
    return comparison("same", "a", "b", [item])


class DurationTests(unittest.TestCase):
    def test_short_batch(self):
        self.assertEqual(decision(blocks(600_000, 500_000)).decision, "advantage")
        self.assertEqual(decision(blocks(300_000, 250_000)).short_cells, 0)
        under = decision(blocks(66_000, 55_000))
        self.assertEqual(under.decision, "inconclusive")
        self.assertEqual(under.baseline_below_goal, 30)
        self.assertEqual(under.candidate_below_goal, 30)
        self.assertEqual(under.short_cells, 1)

    def test_common_drift_keeps_ratio(self):
        self.assertEqual(decision(blocks(600_000, 500_000, 115)).drifting_cells, 0)
        data = blocks(600_000, 500_000, 130)
        self.assertEqual(
            duration(data, "b", 2, 500_000), (0, 250_000, 325_000, False, True)
        )
        drift = decision(data)
        self.assertEqual(drift.decision, "inconclusive")
        self.assertEqual(drift.drifting_cells, 1)
        slow_start = blocks(600_000, 500_000, 70)
        self.assertEqual(decision(slow_start).candidate_below_goal, 10)
        self.assertEqual(decision(slow_start).drifting_cells, 1)

    def test_missing_or_invalid_times(self):
        data = blocks(600_000, 500_000)
        for rows in (data[:-1], [*data, data[0]], blocks(1, 0)):
            with self.assertRaisesRegex(ValueError, "30 positive batches"):
                duration(rows, "b", 2, 500_000)
