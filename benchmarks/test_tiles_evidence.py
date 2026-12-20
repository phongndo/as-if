"""Check the two inference contracts and the separate CPU observations."""

import json
import unittest
from copy import deepcopy

from record import load
from tiles_evidence import ROOT, study


class TileStudies(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = load(ROOT / "tiles-repro.tar.gz")
        cls.m = json.loads(cls.files["manifest.json"])

    def check(self, m):
        study(self.files, "repro", m, {})

    def test_protocol(self):
        self.check(self.m)
        for key, value in (
            ("controller_cpu", 11),
            ("controller_cache", "8-15,24-31"),
            ("cpu", 6),
            ("schedstat", None),
            ("inference_wait", False),
            ("revision", "1" * 40),
            ("suite", "prior"),
            ("clock", "tsc"),
            ("libraries", {}),
            ("weights_sha256", "f" * 64),
            ("command", []),
            ("modes", self.m["modes"] | {"fixed43": "D"}),
        ):
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.check(self.m | {key: value})

    def test_samples(self):
        for key, value in (
            ("units", 64),
            ("seed", 47),
            ("input_sha256", "a" * 64),
            ("output_sha256", "b" * 64),
            ("repetitions", 2),
            ("inference_ns", []),
        ):
            bad = deepcopy(self.m)
            next(iter(bad["runs"].values()))[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.check(bad)
        for index, field, delta in ((2, 1, 60_000_000), (65, 0, 1)):
            bad = deepcopy(self.m)
            next(iter(bad["runs"].values()))["inference_ns"][index][field] += delta
            with self.assertRaisesRegex(ValueError, "contention|CSV"):
                self.check(bad)
        bad = deepcopy(self.m)
        bad["runs"].popitem()
        with self.assertRaisesRegex(ValueError, "missing"):
            self.check(bad)
        with self.assertRaisesRegex(ValueError, "order"):
            self.check(self.m | {"runs": dict(reversed(self.m["runs"].items()))})

    def test_contracts(self):
        refs = {}
        for suite in ("repro", "prior", "stock64", "serial"):
            files = load(ROOT / f"tiles-{suite}.tar.gz")
            study(files, suite, json.loads(files["manifest.json"]), refs)
        # Same prompts; three separate reference vectors per seed.
        self.assertEqual(len(refs), 12)
        for seed in (11, 29, 47):
            hashes = {
                refs[f"prefill64-decode0-{order}-s{seed}"]
                for order in ("serial", "batch", "row")
            }
            self.assertEqual(len(hashes), 3)
        refs["prefill64-decode0-row-s29"] = refs["prefill64-decode0-batch-s29"]
        with self.assertRaisesRegex(ValueError, "changed row"):
            study(self.files, "repro", self.m, refs)
