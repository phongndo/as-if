"""Negative controls for the recorded NMS dispatch and data contracts."""

import json
import unittest
from collections import defaultdict
from copy import deepcopy
from pathlib import Path

from nms_evidence import SUITES, detector, metadata, operator
from record import load


def manifest(name):
    data = load(Path(__file__).with_name("evidence") / (name + ".tar.gz"))
    return json.loads(data["manifest.json"])


class NMSTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.detector = manifest("detector-main")
        cls.operator = manifest("nms-real")
        cls.stress = manifest("nms-stress")

    def test_build(self):
        binaries = {}
        m = self.operator
        metadata("nms-real", "real", m, binaries)
        metadata("detector-main", "detector", self.detector, binaries)
        wrong = deepcopy(m["libraries"])
        next(iter(wrong.values()))["sha256"] = "a" * 64
        for change in (
            {"revision": "3" * 40},
            {"suite": "stress"},
            {"cpu": 27},
            {"command": []},
            {"capture": "a" * 64},
            {"runtime": {}},
            {"libraries": wrong},
            {"libraries": {}},
            {"text_bytes": {}},
        ):
            with self.assertRaises(ValueError):
                metadata("nms-real", "real", m | change, binaries)
        for change in (
            {"weights": "b" * 64},
            {"versions": []},
            {"clock": "CLOCK_REALTIME"},
        ):
            with self.assertRaises(ValueError):
                metadata("detector-main", "detector", self.detector | change, binaries)

    def test_detector(self):
        m = self.detector
        detector(m, "main", defaultdict(list))
        bad = deepcopy(m)
        bad["dispatch"]["coffee"]["calls"][0][2] += 1
        with self.assertRaisesRegex(ValueError, "capture"):
            detector(bad, "main", defaultdict(list))
        with self.assertRaisesRegex(ValueError, "order"):
            detector(m, "alt", defaultdict(list))
        for change in (
            {"repetitions": 2},
            {"output_sha256": "a" * 64},
            {"input_sha256": "b" * 64},
        ):
            bad = deepcopy(m)
            next(iter(bad["runs"].values())).update(change)
            with self.assertRaisesRegex(ValueError, "contract"):
                detector(bad, "main", defaultdict(list))

    def test_operator(self):
        def check(m):
            operator(
                m, SUITES[m["suite"]], self.detector["dispatch"], {}, defaultdict(list)
            )

        check(self.operator)
        check(self.stress)
        for i in (0, 1):
            bad = deepcopy(self.operator)
            bad["dispatch"]["image-s11"][0]["paths"]["sorted_forward_fma"][i] = 0
            with self.assertRaisesRegex(ValueError, "arithmetic, order"):
                check(bad)
        for case in (self.operator, self.stress):
            bad = deepcopy(case)
            bad["runs"].popitem()
            with self.assertRaisesRegex(ValueError, "missing comparison"):
                check(bad)
            bad = deepcopy(case)
            next(iter(bad["runs"].values()))["output_sha256"] = "f" * 64
            with self.assertRaisesRegex(ValueError, "tensors|synthetic"):
                check(bad)
