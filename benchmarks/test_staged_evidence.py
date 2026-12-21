"""Metadata attacks against the staged reciprocal comparison matrix."""

import json
import unittest

from record import load
from staged_evidence import ROOT, TRIALS, tables


def sessions():
    return {
        name: json.loads(load(ROOT / f"staged-{name}.tar.gz")["manifest.json"])
        for name in TRIALS
    }


class StagedTest(unittest.TestCase):
    def test_planned(self):
        groups = tables(sessions())
        for name in TRIALS:
            for rows in groups[name].values():
                self.assertEqual(len(rows), 6)

    def test_missing_layout(self):
        s = sessions()
        for key in list(s["root"]["runs"]):
            if "-alt-" in key:
                del s["root"]["runs"][key]
        with self.assertRaises(ValueError):
            tables(s)

    def test_unplanned(self):
        s = sessions()
        s["inverse"]["runs"]["extra"] = {}
        with self.assertRaises(ValueError):
            tables(s)

    def test_inconsistent_output(self):
        s = sessions()
        row = next(iter(s["inverse"]["runs"].values()))
        row["output_sha256"] = "a" * 64
        with self.assertRaises(ValueError):
            tables(s)

    def test_correlated_input(self):
        s = sessions()
        for m in s.values():
            for key, row in m["runs"].items():
                if "-hot-" in key:
                    row["input_sha256"] = "b" * 64
        with self.assertRaises(ValueError):
            tables(s)

    def test_changed_arm(self):
        s = sessions()
        next(iter(s["root"]["libraries"].values()))["sha256"] = "c" * 64
        with self.assertRaises(ValueError):
            tables(s)

    def test_work(self):
        s = sessions()
        next(iter(s["inverse"]["runs"].values()))["units"] *= 2
        with self.assertRaises(ValueError):
            tables(s)

    def test_clustering(self):
        s = sessions()
        s["lift"]["tiny_lanes_vectors"]["sqrtscattered-s11"][1] = 169
        with self.assertRaises(ValueError):
            tables(s)

    def test_plugin(self):
        s = sessions()
        del s["late"]["artifacts"]["AsIf.so"]
        with self.assertRaises(ValueError):
            tables(s)
