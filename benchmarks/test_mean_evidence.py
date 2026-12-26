"""Break the semantic checks independently of the outer archive pin."""

import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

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

    def test_x87_exclusion(self):
        path = "kernels/square_mean.h"
        data = Path(path).read_bytes()
        original = mean_evidence.measured_header(path, data)
        sha = self.m["artifacts"][path]
        self.assertEqual(record.digest(original), sha)
        start = data.index(b"#if (defined(__x86_64__)")
        moved = original + data[start : data.index(b"#if defined(__FAST_MATH__)")]
        for src in (original, moved, data.replace(b"__SSE2_MATH__", b"__SSE__")):
            with self.assertRaisesRegex(ValueError, "x87 exclusion"):
                mean_evidence.measured_header(path, src)
        wrong = data.replace(b"n >= 32", b"n >= 33")
        self.assertNotEqual(
            record.digest(mean_evidence.measured_header(path, wrong)), sha
        )

    def test_archived_clock_source(self):
        name = "benchmarks/trial.py"
        data = Path(name).read_bytes()
        expected = self.m["artifacts"][name]
        restored = mean_evidence.measured_source(name, data)
        self.assertEqual(record.digest(restored), expected)
        for word in (
            b"ns // 10**9",
            b'"utc_start": utc_second',
            b"record_end_ns=False",
            b"end = time.time_ns()",
        ):
            with self.subTest(word=word), self.assertRaisesRegex(ValueError, "UTC"):
                mean_evidence.measured_source(name, data.replace(word, b"?"))
        # An unrelated edit must still change the archived digest.
        altered = data.replace(b"competing CPU activity", b"ignored CPU activity")
        self.assertNotEqual(
            record.digest(mean_evidence.measured_source(name, altered)), expected
        )

    def test_changed_object(self):
        for name in ("build/mean-timer.o", "build/mean-guarded.o", "ggml.h"):
            changed = self.m["artifacts"] | {name: "1" * 64}
            with self.assertRaisesRegex(ValueError, name):
                mean_evidence.verify_objects(self.m, changed)

    def test_recipe_drift(self):
        path = "benchmarks/mean.mk"
        data = Path(path).read_bytes()
        sha = self.m["artifacts"][path]
        self.assertEqual(record.digest(mean_evidence.measured_bytes(path, data)), sha)
        for src in (
            data.replace(b"644", b"600"),
            data.replace(b"-march=znver5", b"-march=x86-64"),
            data + b"# extra\n",
        ):
            self.assertNotEqual(
                record.digest(mean_evidence.measured_bytes(path, src)), sha
            )

    def test_readonly_header(self):
        # Nix store files are read-only. Run the real staging recipe with
        # a local substitute digest. Model the first, read-only copy too.
        data = b"/* test header */\n"
        mk = (
            Path(__file__)
            .with_name("mean.mk")
            .read_text()
            .replace(
                "b9d78326a718c78caadb2d64663026853f3995587bbce6faf1a35baf1057cbc1",
                record.digest(data),
            )
        )
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            src = root / "ggml.h"
            dst = root / "build/mean-abi/ggml.h"
            src.write_bytes(data)
            src.chmod(0o444)
            dst.parent.mkdir(parents=True)
            dst.write_bytes(b"stale")
            dst.chmod(0o444)

            def stage():
                return subprocess.run(
                    ["make", "-f", "-", "mean-abi", "GGML_INCLUDE=."],
                    cwd=d,
                    check=False,
                    input=mk,
                    text=True,
                    capture_output=True,
                    env={
                        k: v
                        for k, v in os.environ.items()
                        if k not in ("MAKEFLAGS", "MFLAGS", "MAKELEVEL")
                    },
                    timeout=10,
                )

            for _ in range(2):
                result = stage()
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(dst.read_bytes(), data)
                self.assertEqual(src.stat().st_mode & 0o777, 0o444)
            src.unlink()
            src.write_bytes(b"corrupt")
            self.assertNotEqual(stage().returncode, 0)
            self.assertEqual(dst.read_bytes(), data)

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
