"""Negative controls for the explog evidence archive."""

from copy import deepcopy
import json
import unittest

from explog_evidence import ROOT, WORKLOADS, check_explog
from record import load


def manifest():
    return json.loads(load(ROOT / "explog.tar.gz")["manifest.json"])


class ExpLogStudy(unittest.TestCase):
    def test_valid(self):
        groups = check_explog(manifest())
        self.assertEqual(len(groups), len(WORKLOADS))

    def test_reject_tampered_metadata(self):
        m = manifest()
        for key, value in (("revision", "0" * 40), ("cpu", 27), ("schedstat", None)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                check_explog(m | {key: value})
        bad = deepcopy(m)
        bad["artifacts"]["AsIf.so"] = "a" * 64
        with self.assertRaisesRegex(ValueError, "artifact"):
            check_explog(bad)

    def test_reject_tampered_runs(self):
        m = manifest()
        bad = deepcopy(m)
        next(iter(bad["runs"].values()))["output_sha256"] = "f" * 64
        with self.assertRaisesRegex(ValueError, "layout hash"):
            check_explog(bad)
        bad = deepcopy(m)
        bad["runs"].popitem()
        with self.assertRaisesRegex(ValueError, "missing"):
            check_explog(bad)
