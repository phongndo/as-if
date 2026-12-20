"""Negative controls for the hypot and spatial radius-query evidence archives."""

import json
import unittest
from copy import deepcopy

from hypot_evidence import ROOT, SUITES, check_suite
from record import load


def manifest(suite):
    return json.loads(load(ROOT / f"hypot-{suite}.tar.gz")["manifest.json"])


class HypotStudy(unittest.TestCase):
    def test_valid_all(self):
        for suite in SUITES:
            groups = check_suite(manifest(suite), suite)
            self.assertEqual(len(groups), len(SUITES[suite]))

    def test_reject_tampered_metadata(self):
        m = manifest("kernels")
        for key, value in (("revision", "0" * 40), ("cpu", 27), ("schedstat", None)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                check_suite(m | {key: value}, "kernels")
        bad = deepcopy(m)
        bad["artifacts"]["AsIf.so"] = "a" * 64
        with self.assertRaisesRegex(ValueError, "artifact"):
            check_suite(bad, "kernels")
        bad = deepcopy(m)
        bad["non_bit_exact_controls"]["libmvec_f32_rounding_errors"] = 0
        with self.assertRaisesRegex(ValueError, "control"):
            check_suite(bad, "kernels")

    def test_reject_tampered_runs(self):
        m = manifest("spatial")
        bad = deepcopy(m)
        next(iter(bad["runs"].values()))["output_sha256"] = "f" * 64
        with self.assertRaisesRegex(ValueError, "layout hash"):
            check_suite(bad, "spatial")
        bad = deepcopy(m)
        bad["runs"].popitem()
        with self.assertRaisesRegex(ValueError, "missing"):
            check_suite(bad, "spatial")
