"""Reject internally consistent but semantically different exponential reports."""

import json
import unittest

import exp_evidence as trial
import record


class ExponentialTrial(unittest.TestCase):
    def setUp(self):
        self.plan = trial.PLANS[0]
        self.files = record.load(trial.ROOT / "evidence" / "xp-clang.tar.gz")
        self.m = json.loads(self.files["manifest.json"])

    def reject(self, why):
        self.files["manifest.json"] = json.dumps(self.m).encode()
        with self.assertRaisesRegex(ValueError, why):
            trial.checks(self.plan, self.files)

    def test_utc_change_restores_pinned_source(self):
        trial.current(self.m)
        self.m["artifacts"]["benchmarks/trial.py"] = "0" * 64
        with self.assertRaisesRegex(
            ValueError, "changed exponential source benchmarks/trial"
        ):
            trial.current(self.m)

    def test_false_match(self):
        # Both CSV arms give the same hash, but for the relaxed contract.
        key = "xp-clang-compact-wide8-vs-rn8x8-s11"
        stats = self.m["runs"][key]
        old = stats["output_sha256"]
        relaxed = self.m["runs"]["xp-clang-compact-mvec8-vs-mvec16-s11"]
        new = relaxed["output_sha256"]
        self.assertNotEqual(old, new)
        stats["output_sha256"] = new
        name = key + ".csv"
        self.files[name] = self.files[name].replace(old.encode(), new.encode())
        self.reject("oracle output")

    def test_omit_loss(self):
        del self.m["runs"]["xp-clang-compact-rn8x16-vs-rn8x8-s11"]
        self.reject("missing or extra comparisons")

    def test_padding(self):
        self.m["runs"]["xp-clang-d0-host-vs-fma8-s11"]["units"] = 200058
        self.reject("units")

    def test_shared_object(self):
        pins = self.m["artifacts"]
        pins["build/xp-gcc-core.o"] = pins["build/xp-clang-core.o"]
        self.reject("artifact hashes")

    def test_wrong_median(self):
        rows = [{"baseline_ns": str(j + 1), "candidate_ns": "15"} for j in range(30)]
        with self.assertRaisesRegex(ValueError, "paired median"):
            trial.order_interval(rows, {"median_speedup": 1.0})
