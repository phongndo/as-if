"""Challenge the interval calculation, observable and replay separately."""

import json
import unittest

import reduction_record as audit
import reduction_run as run
import reduction_windows as model


class Replay(unittest.TestCase):
    def setUp(self):
        self.record = json.loads(audit.RECORD.read_bytes())

    def test_inputs(self):
        self.record["sources"].pop("tests/oracle/reduction_walk.c")
        with self.assertRaisesRegex(ValueError, "measurement inputs"):
            audit.verify(self.record)

    def test_different_images(self):
        builds = self.record["builds"]
        builds["checked"]["binary"] = builds["optimized"]["binary"]
        with self.assertRaisesRegex(ValueError, "duplicate image"):
            audit.verify(self.record)

    def test_observations(self):
        self.record["builds"]["optimized"]["replies"] = self.record["request"]
        with self.assertRaisesRegex(ValueError, "build optimized"):
            audit.verify(self.record)

    def test_repeated_window(self):
        rows = self.record["rows"]
        rows[1] = rows[0]
        with self.assertRaisesRegex(ValueError, "window rows"):
            audit.verify(self.record)

    def test_agreeing_counts(self):
        # Preserve the number of rows and the total number of calls. Also
        # repair both transcript digests. The per-row coverage must fail.
        rows = self.record["rows"]
        for i, change in enumerate([-1, 1]):
            prefix, count = rows[i].rsplit(" ", 1)
            rows[i] = f"{prefix} {int(count) + change}"
        for build in self.record["builds"].values():
            build["rows"] = run.digest(("\n".join(rows) + "\n").encode())
        with self.assertRaisesRegex(ValueError, "window rows"):
            audit.verify(self.record)

    def test_lost_control(self):
        self.record["controls"] -= 1
        with self.assertRaisesRegex(ValueError, "probe request"):
            audit.verify(self.record)


class Arithmetic(unittest.TestCase):
    def test_negative_displacement(self):
        # The reduced coefficient at the first disagreement can be negative.
        for m in range(2, 16):
            for slope in range(-2 * m, 2 * m):
                for b in (-37, -1, 0, 2 * m + 1):
                    exact = sum((slope * i + b) // m for i in range(9))
                    self.assertEqual(model.floor_sum(9, m, slope, b), exact)

    def test_published_probes(self):
        doc = run.BASE.parents[1] / "docs/reduction-windows.md"
        self.assertIn(audit.probe_table(), doc.read_text())

    def test_distinct_queries(self):
        data, replies = run.fixtures(model.rows())
        requests = {data[k : k + 52] for k in range(0, len(data), 52)}
        self.assertEqual(len(requests) * 52, len(data))
        self.assertEqual(len(requests), len(replies.splitlines()))
        self.assertEqual(len(requests), 4152)
        changed = int(model.table_bits(), 2) ^ (3 << 71)
        for query in run.SUITES["trig"]:
            self.assertIn(run.packet(changed, query), requests)

    def test_two_safe_changes(self):
        t = int(model.table_bits(), 2)
        x, y = 1 << (58 + 13), 1 << (58 + 14)
        probe = run.SUITES["trig"][0]
        value = run.answer(t, probe)
        self.assertEqual(run.answer(t ^ x, probe), value)
        self.assertEqual(run.answer(t ^ y, probe), value)
        self.assertNotEqual(run.answer(t ^ x ^ y, probe), value)

    def test_projection(self):
        # A large displacement can change the integer quotient without
        # changing a particular low slice. More than one input matters.
        c = 7

        def quotient(t, m):
            return m * t // 8

        self.assertNotEqual(quotient(c, 4), quotient(c + 64, 4))
        self.assertEqual(quotient(c, 4) % 32, quotient(c + 64, 4) % 32)
        self.assertNotEqual(quotient(c, 5) % 32, quotient(c + 64, 5) % 32)
        self.assertLess(model.margins(c, 8, 4, 8)[1], 64)
