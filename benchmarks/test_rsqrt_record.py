"""The inverse-root record has to pin both builds, every phase and every control."""

import json
import sys
import unittest
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
with patch.object(sys, "path", [str(ROOT), str(ROOT / "tests" / "oracle"), *sys.path]):
    from tests.oracle import rsqrt_record as log


class InverseRootRecord(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads(log.ARCHIVE.read_bytes(), object_pairs_hook=log.unique)

    def test_archive(self):
        log.verify(self.record)
        self.assertEqual(len(self.record["runs"]), 4 + 1 + 16)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            json.loads('{"status": 1, "status": 0}', object_pairs_hook=log.unique)

    def test_origin(self):
        for field, value in (
            ("base", "unknown"),
            ("end", self.record["start"]),
            ("kernel", "unknown"),
            ("machine", "aarch64"),
            ("cpu", "unknown"),
            ("clang", "unknown"),
        ):
            with self.subTest(field=field), self.assertRaises(ValueError):
                log.verify(self.record | {field: value})

    def test_build_identity(self):
        builds = self.record["builds"]
        for name, key, value in (
            ("scalar", "vrsqrt14ps", 1),
            ("vector", "vrsqrt14ps", 0),
            ("vector", "vrsqrt14ps", True),
            ("vector", "sha256", builds["scalar"]["sha256"]),
            ("vector", "build", builds["vector"]["build"] + " -ffast-math"),
            ("shift", "sources", builds["vector"]["sources"]),
            ("lane", "sources", builds["vector"]["sources"]),
        ):
            changed = deepcopy(self.record)
            changed["builds"][name][key] = value
            with self.subTest(name=name, key=key), self.assertRaises(ValueError):
                log.verify(changed)

    def test_each_phase(self):
        for i in range(16):
            for fault in ("omit", "repeat", "count"):
                changed = deepcopy(self.record)
                runs = changed["runs"]
                j = i + 5
                self.assertEqual(runs[j]["command"], f"./vector --full-avx512 {i}")
                if fault == "omit":
                    del runs[j]
                elif fault == "repeat":
                    runs[j] = runs[j - 1]
                else:
                    runs[j]["output"][-1] = runs[j]["output"][-1].replace(
                        "4294967296", "4294967295"
                    )
                with self.subTest(phase=i, fault=fault), self.assertRaises(ValueError):
                    log.verify(changed)

    def test_diagnostic_not_just_failure(self):
        for j in range(4):
            for change in ({"status": 0}, {"status": True}, {"output": ["crash"]}):
                changed = deepcopy(self.record)
                changed["runs"][j].update(change)
                with (
                    self.subTest(index=j, change=change),
                    self.assertRaises(ValueError),
                ):
                    log.verify(changed)
