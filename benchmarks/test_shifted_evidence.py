"""Alter retained data in memory, below the whole-archive identity check."""

import json
import unittest

from record import load
from shifted_evidence import ROOT, TRIALS, replay, study


def archive(name):
    return load(ROOT / f"{name}.tar.gz")


def replace_manifest(files, m):
    return files | {"manifest.json": json.dumps(m).encode()}


class ShiftedStudy(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = TRIALS["shifted"]
        cls.files = archive("shifted")

    def setUp(self):
        self.m = json.loads(self.files["manifest.json"])
        self.runs = self.m["runs"]
        self.first = next(iter(self.runs))

    def test_planned(self):
        for name, n, example, losses in (
            ("shifted", 180, "bench-shift-full-queries-vs-permute-s47", 0),
            ("shifted-network", 270, "bench-network-full-network-vs-ordered-s11", 15),
            ("shifted-levels", 588, "bench-levels-gcc-tiny-direct-vs-pivots-s11", 30),
            (
                "shifted-compilers",
                504,
                "bench-rank-clang-tiny-twoheap-vs-ordered-s11",
                30,
            ),
        ):
            runs, counts = study(TRIALS[name], archive(name))
            self.assertEqual(len(runs), n)
            self.assertEqual(counts.keys(), runs.keys())
            self.assertEqual(counts[example], (losses, 0))

    def test_environment(self):
        for key, value in (
            ("command", []),
            ("revision", "0" * 40),
            ("cpu", 14.0),
            ("schedstat", None),
            ("exploratory", 0),
            ("changes", False),
            ("clang", "gcc"),
        ):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, key):
                study(self.plan, replace_manifest(self.files, self.m | {key: value}))
        files = archive("shifted-compilers")
        for group, key, field in (
            ("artifacts", "benchmarks/shifted.py", ""),
            ("libraries", "build/bench-rank-gcc-alt.so", "sha256"),
            ("libraries", "build/bench-rank-clang.so", "text"),
        ):
            m = json.loads(files["manifest.json"])
            if field:
                m[group][key][field] = "a" * 64
            else:
                m[group][key] = "a" * 64
            with (
                self.subTest(key=key),
                self.assertRaisesRegex(ValueError, "artifact|library"),
            ):
                study(TRIALS["shifted-compilers"], replace_manifest(files, m))

    def test_counters(self):
        windows = self.m["windows"]
        for key, value in (
            ("wait_ns", False),
            ("elapsed_ns", 500_000_000.0),
            ("ticks", 1),
            ("foreign", float("nan")),
            ("peak", 0.01),
            ("sibling", True),
        ):
            bad = self.m | {"windows": [windows[0] | {key: value}, *windows[1:]]}
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "activity"):
                study(self.plan, replace_manifest(self.files, bad))
        for bad, reason in (
            ({"windows": windows[1:]}, "scheduler"),
            ({"utc_end": self.m["utc_start"]}, "duration"),
            ({"activity": self.m["activity"] | {"wait_ns": 0}}, "scheduler"),
        ):
            with self.assertRaisesRegex(ValueError, reason):
                study(self.plan, replace_manifest(self.files, self.m | bad))
        # Keep the cumulative wait consistent while exceeding a window limit.
        bad = self.m | {
            "activity": self.m["activity"]
            | {"wait_ns": self.m["activity"]["wait_ns"] + 10_000_000},
            "windows": [
                windows[0] | {"wait_ns": windows[0]["wait_ns"] + 10_000_000},
                *windows[1:],
            ],
        }
        with self.assertRaisesRegex(ValueError, "contention"):
            replay(self.plan, replace_manifest(self.files, bad))
        busy = self.m["cpu_ticks_total_busy"]["cpu30"]
        for value, reason in (
            (False, "CPU ticks"),
            (-1, "CPU ticks"),
            (1, "cumulative"),
        ):
            busy[1] = value
            with self.assertRaisesRegex(ValueError, reason):
                study(self.plan, replace_manifest(self.files, self.m))

    def test_schedule(self):
        for runs, reason in (
            ({k: v for k, v in self.runs.items() if "-alt-" not in k}, "missing"),
            (self.runs | {"extra": {}}, "extra"),
            (dict(reversed(self.runs.items())), "order"),
        ):
            with self.assertRaisesRegex(ValueError, reason):
                study(self.plan, replace_manifest(self.files, self.m | {"runs": runs}))
        with self.assertRaisesRegex(ValueError, "CSV coverage"):
            study(self.plan, self.files | {"extra.csv": b""})
        duplicate = b'{"cpu": 14,' + self.files["manifest.json"][1:]
        with self.assertRaisesRegex(ValueError, "duplicate"):
            study(self.plan, self.files | {"manifest.json": duplicate})

    def test_oracle(self):
        # Corrupt all occurrences together, including both CSV output columns.
        first = self.runs[self.first]
        for side in ("input", "output"):
            old = first[side + "_sha256"].encode()
            files = {k: data.replace(old, b"a" * 64) for k, data in self.files.items()}
            with (
                self.subTest(side=side),
                self.assertRaisesRegex(ValueError, "oracle " + side),
            ):
                study(self.plan, files)

    def test_numeric_fields(self):
        stats = self.runs[self.first]
        for key, value, reason in (
            ("units", 262144.0, "units"),
            ("seed", 11.0, "seed"),
            ("blocks", 30.0, "blocks"),
            ("repetitions", float(stats["repetitions"]), "repetitions"),
            ("repetitions", True, "repetitions"),
            ("median_speedup", float("nan"), "statistics"),
            ("baseline_ns_per_unit", False, "statistics"),
            ("bootstrap_95", [1.0, float("inf")], "statistics"),
        ):
            self.runs[self.first] = stats | {key: value}
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, reason):
                study(self.plan, replace_manifest(self.files, self.m))

    def test_blocks(self):
        csv = self.first + ".csv"
        data = self.files[csv]
        header, block, *rest = data.splitlines(keepends=True)
        with self.assertRaisesRegex(ValueError, "CSV header"):
            study(self.plan, self.files | {csv: b"block," + data})
        with self.assertRaisesRegex(ValueError, "block count"):
            study(self.plan, self.files | {csv: header + block + b"".join(rest[:-1])})
        for index, value, reason in (
            (0, b"00", "malformed block"),
            (1, b"1_000_000", "malformed block"),
            (2, b"99999999999", "timers"),
            (4, b"a" * 64, "output hash"),
            (5, b"offsets", "randomized order"),
            (6, b"9\r\n", "malformed block"),
        ):
            fields = block.split(b",")
            fields[index] = value
            bad = header + b",".join(fields) + b"".join(rest)
            with self.subTest(index=index), self.assertRaisesRegex(ValueError, reason):
                replay(self.plan, self.files | {csv: bad})

    def test_statistics(self):
        # Mutate the first run so validation stops after at most one bootstrap.
        stats = self.runs[self.first]
        for key, value, reason in (
            ("candidate_ns_per_unit", 1.0, "candidate time"),
            ("median_speedup", 1.0, "median_speedup"),
            ("bootstrap_95", [0.1, 1.0], "bootstrap_95"),
        ):
            self.runs[self.first] = stats | {key: value}
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, reason):
                replay(self.plan, replace_manifest(self.files, self.m))
