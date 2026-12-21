"""Break the semantic checks independently of the outer archive pin."""

import json
import unittest

import mean_evidence
import record


class OrderedMean(unittest.TestCase):
    def setUp(self):
        self.plan = mean_evidence.PLANS[0]
        self.files = record.load(mean_evidence.ROOT / "mean.tar.gz")
        self.m = json.loads(self.files["manifest.json"])
        self.key = "mean-d0-ggml-vs-guarded-s11"

    def reject(self, reason):
        self.files["manifest.json"] = json.dumps(self.m).encode()
        with self.assertRaisesRegex(ValueError, reason):
            mean_evidence.study(self.plan, self.files)

    def test_wrong_capture(self):
        # All hashes agree with each other after swapping both the inputs
        # and the outputs for the other step. The frame sizes agree too.
        runs = self.m["runs"]
        for field in ("input_sha256", "output_sha256"):
            old = runs[self.key][field]
            new = runs[self.key.replace("d0", "d1")][field]
            self.assertNotEqual(old, new)
            path = self.key + ".csv"
            self.files[path] = self.files[path].replace(old.encode(), new.encode())
            runs[self.key][field] = new
        self.reject("oracle input")

    def test_hide_fallback(self):
        for key in list(self.m["runs"]):
            if "-cliff-" in key:
                del self.m["runs"][key]
                del self.files[key + ".csv"]
        self.reject("missing or extra comparisons")

    def test_wrong_units(self):
        self.m["runs"][self.key]["units"] = 400
        self.reject("units")

    def test_wrong_link_order(self):
        self.m["libraries"]["build/mean-alt.so"] = self.m["libraries"].pop(
            "build/mean.so"
        )
        self.reject("library hashes")

    def test_stale_kernel(self):
        self.m["artifacts"]["kernels/square_mean.h"] = "1" * 64
        self.reject("artifact hashes")
        with self.assertRaisesRegex(ValueError, "historical source differs"):
            mean_evidence.current(self.files)

    def test_repeated_order(self):
        import mean

        class Timer:
            def __init__(self, edit):
                self.edit = edit

            def measure(self, op, first, n, reps):
                visits = self.edit(list(range(n)) * reps)
                for j in visits:
                    op(None, first + 336 + 672 * j)

        mean.confirm_order(Timer(lambda xs: xs), 4096, 8)
        for edit in (
            lambda xs: xs[:8],
            lambda xs: xs[::-1],
            lambda xs: [0] + xs[:-1],
        ):
            with self.assertRaisesRegex(ValueError, "timer dropped"):
                mean.confirm_order(Timer(edit), 4096, 8)
