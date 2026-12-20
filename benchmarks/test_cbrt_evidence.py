"""Negative controls for the cbrt evidence archive."""

import json
import unittest
from copy import deepcopy

from cbrt_evidence import ROOT, WORKLOADS, check_cbrt
from record import load


def manifest():
    return json.loads(load(ROOT / "cbrt.tar.gz")["manifest.json"])


class CbrtStudy(unittest.TestCase):
    def test_valid(self):
        groups = check_cbrt(manifest())
        self.assertEqual(len(groups), len(WORKLOADS))

    def test_reject_tampered_metadata(self):
        m = manifest()
        for key, value in (("revision", "0" * 40), ("cpu", 27), ("schedstat", None)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                check_cbrt(m | {key: value})
        bad = deepcopy(m)
        bad["artifacts"]["AsIf.so"] = "a" * 64
        with self.assertRaisesRegex(ValueError, "artifact"):
            check_cbrt(bad)
        bad = deepcopy(m)
        bad["non_bit_exact_controls"]["libmvec_cbrtf_rounding_errors"] = 0
        with self.assertRaisesRegex(ValueError, "control"):
            check_cbrt(bad)

    def test_reject_tampered_runs(self):
        m = manifest()
        bad = deepcopy(m)
        next(iter(bad["runs"].values()))["output_sha256"] = "f" * 64
        with self.assertRaisesRegex(ValueError, "layout hash"):
            check_cbrt(bad)
        bad = deepcopy(m)
        bad["runs"].popitem()
        with self.assertRaisesRegex(ValueError, "missing"):
            check_cbrt(bad)
