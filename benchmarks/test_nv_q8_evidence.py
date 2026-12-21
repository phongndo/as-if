"""Changing the comparison contract or the captured trace must fail independently of the archive pin."""

import json
import unittest

import nv_q8_evidence as evidence
import record


class DotStudies(unittest.TestCase):
    def setUp(self):
        self.load(evidence.PLANS[0])
        self.key = "nvq-up-hot-ggml-vs-x86-s11"

    def load(self, plan):
        self.plan = plan
        self.files = record.load(evidence.ROOT / (plan.name + ".tar.gz"))
        self.data = json.loads(self.files["manifest.json"])
        self.rows = self.data["runs"]

    def check_bad(self, reason):
        self.files["manifest.json"] = json.dumps(self.data).encode()
        with self.assertRaisesRegex(ValueError, reason):
            evidence.study(self.plan, self.files)

    def test_wrong_tree(self):
        wrong = self.rows["nvq-up-hot4-half-vs-lift-s11"]
        correct = self.rows[self.key]
        self.assertEqual(wrong["input_sha256"], correct["input_sha256"])
        self.assertNotEqual(wrong["output_sha256"], correct["output_sha256"])
        # Change the manifest and both CSV outputs consistently.
        path = self.key + ".csv"
        self.files[path] = self.files[path].replace(
            correct["output_sha256"].encode(), wrong["output_sha256"].encode()
        )
        correct["output_sha256"] = wrong["output_sha256"]
        self.check_bad("oracle output")

    def test_substitute_capture(self):
        self.rows[self.key]["input_sha256"] = self.rows[self.key[:-2] + "47"][
            "input_sha256"
        ]
        self.check_bad("oracle input")

    def test_removed_pack(self):
        for key in tuple(self.rows):
            if "-pack-" in key:
                del self.rows[key]
                del self.files[key + ".csv"]
        self.check_bad("missing or extra comparisons")

    def test_wrong_source(self):
        self.data["artifacts"]["kernels/x86_64/nv_q8.h"] = "0" * 64
        self.check_bad("artifact hashes")
        with self.assertRaisesRegex(ValueError, "historical source differs"):
            evidence.current(self.files)

    def test_short_window(self):
        evidence.exclusion()
        self.data["windows"][0]["elapsed_ns"] = 499_999_999
        self.check_bad("invalid activity counters")

    def test_removed_stock(self):
        self.load(evidence.MERGE[0])
        for key in tuple(self.rows):
            if "-row-vs-merge-" in key:
                del self.rows[key]
                del self.files[key + ".csv"]
        self.check_bad("missing or extra comparisons")

    def test_wrong_plugin(self):
        self.load(evidence.MERGE[1])
        self.assertIn("llvm/PinMerge.cpp", self.data["artifacts"])
        self.data["artifacts"]["llvm/PinMerge.cpp"] = "0" * 64
        self.check_bad("artifact hashes")
        with self.assertRaisesRegex(ValueError, "historical source differs"):
            evidence.current(self.files)

    def test_substitute_binary(self):
        self.load(evidence.MERGE[1])
        self.data["libraries"] = json.loads(
            record.load(evidence.ROOT / "nvpm.tar.gz")["manifest.json"]
        )["libraries"]
        self.check_bad("library hashes")

    def test_skip_prefix(self):
        self.load(evidence.EDGES[0])
        for key in tuple(self.rows):
            if "-64-hot-" in key:
                del self.rows[key]
                del self.files[key + ".csv"]
        self.check_bad("missing or extra comparisons")

    def test_wrong_prefix(self):
        self.load(evidence.EDGES[1])
        self.rows["nvpe-alt-64-hot-row-vs-factor3-s47"]["input_sha256"] = self.rows[
            "nvpe-alt-128-hot-row-vs-factor3-s47"
        ]["input_sha256"]
        self.check_bad("oracle input")

    def test_scale_compiler(self):
        self.load(evidence.SCALE[0])
        self.data["gcc"] = self.data["clang"]
        self.check_bad("unexpected gcc")
        self.load(evidence.SCALE[1])
        self.data["artifacts"]["gcc-cc1"] = self.data["artifacts"]["clang"]
        self.check_bad("artifact hashes")

    def test_scale_missing_loss(self):
        self.load(evidence.SCALE[0])
        key = "nvqs-up-hot-c_raw-vs-c_grouped-s47"
        self.assertLess(self.rows[key]["median_speedup"], 1)
        del self.rows[key]
        del self.files[key + ".csv"]
        self.check_bad("missing or extra comparisons")

    def test_scale_counter(self):
        evidence.scale_exclusion()
        self.load(evidence.SCALE[0])
        self.data["cpu_ticks_total_busy"]["cpu4"][0] -= 20
        self.check_bad("invalid CPU ticks")
