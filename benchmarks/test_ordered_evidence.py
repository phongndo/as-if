"""Exercise semantic checks under a recomputed outer file hash."""

import json
import unittest
from pathlib import Path
from unittest.mock import patch

import mean_evidence
import ordered_evidence as trial
import record


class CompilerTrial(unittest.TestCase):
    def setUp(self):
        self.plan = trial.PLANS[0]
        self.files = record.load(mean_evidence.ROOT / "ordered.tar.gz")
        self.m = json.loads(self.files["manifest.json"])
        self.key = "ordered-merged-stock-vs-optimized-s11"

    def reject(self, why):
        self.files["manifest.json"] = json.dumps(self.m).encode()
        with self.assertRaisesRegex(ValueError, why):
            trial.study(self.plan, self.files)

    def test_changed_preparation(self):
        a = self.m["artifacts"]
        a["build/loop-prepared.o.body"] = a["build/loop-optimized.o.body"]
        self.reject("preparation control")

    def test_hide_gcc(self):
        for key in list(self.m["runs"]):
            if "-gcc-" in key:
                del self.m["runs"][key]
                del self.files[key + ".csv"]
        self.reject("missing or extra comparisons")

    def test_drop_observer(self):
        key = self.key.replace("stock-vs-optimized", "tile8-vs-observed")
        del self.m["runs"][key]
        del self.files[key + ".csv"]
        self.reject("missing or extra comparisons")

    def test_replay_compiler(self):
        # The plugin changed to decline x87. Its two new local includes
        # need independent coverage, even without the study toolchain.
        self.assertEqual(
            set(trial.REPLAY_COMPILER),
            {
                "llvm/ordered.mk",
                "llvm/OrderedMean.cpp",
                "llvm/HardwareFP.h",
                "llvm/OrderedTarget.h",
                "build/OrderedMean.so",
            },
        )
        trial.current(self.files, False)
        read = Path.read_bytes
        for name in (
            "llvm/ordered.mk",
            "llvm/OrderedMean.cpp",
            "llvm/HardwareFP.h",
            "llvm/OrderedTarget.h",
            "tests/llvm/ordered_mean.c",
            "benchmarks/trial.py",
        ):

            def mutate(path, name=name):
                return read(path) + (b" " if str(path) == name else b"")

            with (
                self.subTest(name=name),
                patch.object(Path, "read_bytes", mutate),
                self.assertRaisesRegex(ValueError, name),
            ):
                trial.current(self.files, False)

    def test_shared_wrong_output(self):
        runs = self.m["runs"]
        # Comparing both arms to the wrong but equally sized fixture would pass
        # internal agreement checks. The pinned integer oracle must reject it.
        other = runs[self.key.replace("merged", "cliff")]["output_sha256"]
        right = runs[self.key]["output_sha256"]
        path = self.key + ".csv"
        self.assertEqual(self.files[path].count(right.encode()), 60)
        self.assertNotEqual(right, other)
        self.files[path] = self.files[path].replace(right.encode(), other.encode())
        runs[self.key]["output_sha256"] = other
        self.reject("oracle output")

    def test_unused_cpu_accounting(self):
        # An actual rejected trial had good timing-core totals and a
        # discrepancy on another CPU. Check all 32, including the idle ones.
        self.m["cpu_ticks_total_busy"]["cpu1"][0] = self.m["activity"]["ticks"] - 16
        self.reject("invalid CPU ticks")

    def test_shuffled_runs(self):
        runs = self.m["runs"]
        runs[self.key] = runs.pop(self.key)
        self.reject("comparison order")
