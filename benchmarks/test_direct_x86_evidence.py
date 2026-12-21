"""A successful generic timing archive can still fail the study protocol."""

import json
import unittest
from pathlib import Path

import paired_evidence
import record


class DirectX86(unittest.TestCase):
    def test_rejected_session(self):
        path = Path(__file__).with_name("evidence") / "direct-x86.tar.gz"
        files = record.load(path)
        m = json.loads(files["manifest.json"], object_pairs_hook=record.unique_fields)
        self.assertEqual(m["status"], "complete")
        self.assertEqual(m["activity"]["elapsed_ns"], 103307053449)
        self.assertEqual(m["cpu_ticks_total_busy"]["cpu2"], [10322, 121])
        self.assertEqual(m["cpu_ticks_total_busy"]["cpu21"], [10322, 19])
        with self.assertRaisesRegex(ValueError, "invalid CPU ticks"):
            paired_evidence.counters(m)
