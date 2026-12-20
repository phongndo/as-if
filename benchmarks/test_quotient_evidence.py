"""Mutation checks for the frozen quotient data, in addition to test_record."""

import gzip
import json
import unittest
from copy import deepcopy

from quotient_evidence import ROOT, compiler, measurements
from record import load


class QuotientTests(unittest.TestCase):
    def test_compiler(self):
        m = json.loads(gzip.decompress((ROOT / "passes-quotient.json.gz").read_bytes()))
        bad = deepcopy(m)
        bad["inputs"]["difference-fixture"]["source"] = "a" * 64
        with self.assertRaisesRegex(ValueError, "fixtures"):
            compiler(bad)
        with self.assertRaisesRegex(ValueError, "sequence"):
            compiler(m | {"pass_observations": m["pass_observations"][:-1]})

    def test_filter(self):
        m = json.loads(load(ROOT / "quotient-difference.tar.gz")["manifest.json"])
        self.assertEqual(len(measurements(m, "difference", {})), 15)
        for change in (
            {"clock": "tsc"},
            {"suite": "power"},
            {"schedstat": None},
            {"cpu": 27},
            {"revision": "0" * 40},
            {"libraries": {}},
            {"artifacts": m["artifacts"] | {"quotient-input.ll": "a" * 64}},
        ):
            with self.assertRaises(ValueError):
                measurements(m | change, "difference", {})
        bad = deepcopy(m)
        bad["runs"].popitem()
        with self.assertRaisesRegex(ValueError, "missing"):
            measurements(bad, "difference", {})
        for change in (
            {"units": 1},
            {"output_sha256": "b" * 64},
            {"input_sha256": "f" * 64},
        ):
            bad = deepcopy(m)
            next(iter(bad["runs"].values())).update(change)
            with self.assertRaisesRegex(ValueError, "length|inconsistent"):
                measurements(bad, "difference", {})
