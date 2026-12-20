import io
import random
import tarfile
import tempfile
import unittest
from pathlib import Path

from record import comparison, encode, host, load


class RecordTests(unittest.TestCase):
    def test_rejected_runs(self):
        window = {"ticks": 50, "sibling": 0, "foreign": 0.1, "peak": 0.1}
        m = {
            "revision": "0" * 40,
            "status": "complete",
            "exploratory": False,
            "changes": "",
            "windows": [window],
            "activity": window,
            "cpu": 0,
            "topology/thread_siblings_list": "0,1",
            "cpu_ticks_total_busy": {"cpu0": [50, 50], "cpu1": [50, 0]},
        }
        host(m)
        observed = window | {"elapsed_ns": 500000000, "wait_ns": 5000000}
        scheduled = m | {
            "schedstat": "thread-self",
            "windows": [observed],
            "activity": observed,
        }
        host(scheduled)
        for bad in ({"wait_ns": 5000001}, {"wait_ns": -1}, {"elapsed_ns": 0}):
            for change in ({"activity": observed | bad}, {"windows": [observed | bad]}):
                with self.assertRaisesRegex(ValueError, "contention"):
                    host(scheduled | change)
        for bad in (
            {"status": "excluded"},
            {"status": "incomplete"},
            {"changes": "M source"},
            {"exploratory": True},
            {"windows": [window | {"peak": 0.8}]},
            {"activity": window | {"sibling": 0.06}},
            {"cpu_ticks_total_busy": {"cpu0": [50, 50], "cpu1": [50, 5]}},
        ):
            with self.assertRaises(ValueError):
                host(m | bad)

    def test_archive(self):
        files = {"manifest.json": b"{}", "one.csv": b"example\n"}
        raw = encode(files)
        self.assertEqual(encode(dict(reversed(list(files.items())))), raw)
        with tarfile.open(mode="r:gz", fileobj=io.BytesIO(raw)) as f:
            self.assertEqual(set(f.getnames()), set(files))
        with tempfile.TemporaryDirectory(dir="build") as tmp:
            path = Path(tmp) / "test.tar.gz"
            path.write_bytes(raw)
            self.assertEqual(load(path), files)
        with self.assertRaises(ValueError):
            encode({"../escape.csv": b""})

    def test_order_hash_and_statistics(self):
        name = "layout-task-a-vs-b-s11"
        rng = random.Random("11:" + name)
        rows = []
        for i in range(30):
            order = ["a", "b"]
            rng.shuffle(order)
            rows.append(
                {
                    "block": str(i),
                    "baseline_ns": "120",
                    "candidate_ns": "60",
                    "baseline_hash": "b" * 64,
                    "candidate_hash": "b" * 64,
                    "first": order[0],
                    "repetitions": "3",
                }
            )
        summary = {
            "blocks": 30,
            "units": 2,
            "seed": 11,
            "repetitions": 3,
            "baseline_ns_per_unit": 20,
            "candidate_ns_per_unit": 10,
            "median_speedup": 2,
            "bootstrap_95": [2, 2],
            "input_sha256": "a" * 64,
            "output_sha256": "b" * 64,
        }
        comparison(name, summary, rows)
        for bad in (
            {"first": "unknown"},
            {"candidate_hash": "0" * 64},
            {"block": "1"},
            {"repetitions": "4"},
        ):
            with self.assertRaises(ValueError):
                comparison(name, summary, [rows[0] | bad, *rows[1:]])
        with self.assertRaises(ValueError):
            comparison(name, summary | {"median_speedup": 3}, rows)
