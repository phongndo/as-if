"""Negative controls for the BF16 FMA records and their cross-suite bindings."""

import gzip
import io
import json
import unittest
from contextlib import redirect_stdout
from copy import deepcopy

from bfone import SUITES
from bfone_evidence import ROOT, compiler, complete, measurements
from record import load


def manifest(suite):
    return json.loads(load(ROOT / f"bfone-{suite}.tar.gz")["manifest.json"])


class BFOneStudy(unittest.TestCase):
    def test_compiler(self):
        m = json.loads(gzip.decompress((ROOT / "passes-bfone.json.gz").read_bytes()))
        bad = deepcopy(m)
        bad["inputs"]["bfpack-zen-stock"]["bitcode"] = "a" * 64
        with self.assertRaisesRegex(ValueError, "fixtures"):
            compiler(bad)
        with self.assertRaisesRegex(ValueError, "sequence"):
            compiler(m | {"pass_observations": m["pass_observations"][2:]})
        bad = deepcopy(m)
        next(r for r in bad["pass_observations"] if r[1] == "pass")[2] = (
            "1.0 (100%) OddPass"
        )
        with (
            redirect_stdout(io.StringIO()),
            self.assertRaisesRegex(ValueError, "timings"),
        ):
            compiler(bad)

    def test_contract(self):
        m = manifest("hot")
        self.assertEqual(len(measurements(m, "hot", {})), 16)
        for key, value in (
            ("clock", "tsc"),
            ("command", []),
            ("suite", "legal"),
            ("revision", "0" * 40),
            ("cpu", 27),
            ("schedstat", None),
            ("libraries", {}),
            ("schedule", "b" * 64),
            ("data", {}),
        ):
            with self.subTest(key=key), self.assertRaises(ValueError):
                measurements(m | {key: value}, "hot", {})
        bad = deepcopy(m)
        bad["images"]["alt"]["symbols"]["zen_clean_bfloat_fma"][0] += 16
        with self.assertRaisesRegex(ValueError, "mapped code"):
            measurements(bad, "hot", {})
        with self.assertRaisesRegex(ValueError, "IR or objects"):
            measurements(
                m | {"artifacts": m["artifacts"] | {"bfone.o": "e" * 64}}, "hot", {}
            )

    def test_runs(self):
        m = manifest("hot")
        for key, value in (
            ("units", 1),
            ("seed", 47),
            ("input_sha256", "a" * 64),
            ("output_sha256", "b" * 64),
        ):
            bad = deepcopy(m)
            next(iter(bad["runs"].values()))[key] = value
            with (
                self.subTest(key=key),
                self.assertRaisesRegex(ValueError, "normalization"),
            ):
                measurements(bad, "hot", {})
        with self.assertRaisesRegex(ValueError, "order"):
            measurements(m | {"runs": dict(reversed(m["runs"].items()))}, "hot", {})
        m["runs"].popitem()
        with self.assertRaisesRegex(ValueError, "missing"):
            measurements(m, "hot", {})

    def test_counts(self):
        data = {}
        for suite in SUITES:
            measurements(manifest(suite), suite, data)
        complete(data)
        data["mode0-4096-s11"][2][1] += 1
        with self.assertRaisesRegex(ValueError, "changed data"):
            measurements(manifest("legal"), "legal", data)
        with self.assertRaisesRegex(ValueError, "digest"):
            complete(data)
