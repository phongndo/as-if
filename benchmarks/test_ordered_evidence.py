"""Exercise semantic checks under a recomputed outer file hash."""

import json
import unittest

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
