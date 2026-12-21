import csv
import ctypes as ct
import gzip
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from trial import Buffer, Session, activity, difference, digest, wait_ok, wait_time


class BufferTests(unittest.TestCase):
    def test_alignment_and_ownership(self):
        for offset in (0, 2, 4, 60):
            buf = Buffer(33, offset)
            if buf.ptr.value is None:
                self.fail("null buffer")
            self.assertEqual(buf.ptr.value % 64, offset)
            self.assertEqual(bytes(buf.view), bytes(33))
            buf.clear(0xA5)
            self.assertEqual(digest(buf.view), digest(bytes([0xA5]) * 33))
            ct.memset(buf.ptr.value + 32, 0xFF, 1)
            self.assertEqual(buf.view[-1], 0xFF)
            self.assertEqual(bytes(buf.buf).count(b"\0"), 63 + offset)


class TrialTests(unittest.TestCase):
    def test_finish_retains_the_checked_sample(self):
        s = Session.__new__(Session)
        s.cpu, s.sibling, s.team_cpus = 0, 1, None
        s.start_sched = (0, 0)
        s.before = {"cpu0": [0, 0], "cpu1": [0, 0]}
        s.check_pin = lambda: None
        # Just one tick after the last sample can move a quiet run past
        # the activity limit. Both the gate and the record need sample A.
        a = {"cpu0": [100, 99], "cpu1": [100, 5]}
        b = {"cpu0": [101, 99], "cpu1": [101, 6]}
        with (
            tempfile.TemporaryDirectory() as path,
            patch("trial.scheduler", return_value=(10**9, 0)),
        ):
            s.out = Path(path)
            archive = s.out / "manifest.json"
            for failure in ("", "busy", "empty", "audit"):
                s.previous, s.previous_sched = s.before, s.start_sched
                s.metadata = {
                    "status": "incomplete",
                    "windows": [],
                    "runs": {} if failure == "empty" else {"x": {}},
                }
                sample, other = (b, a) if failure == "busy" else (a, b)

                def check(metadata, sample=sample, failure=failure):
                    self.assertEqual(metadata["status"], "incomplete")
                    self.assertEqual(metadata["cpu_ticks_total_busy"], sample)
                    if failure == "audit":
                        raise ValueError("injected inconsistency")

                with (
                    self.subTest(failure=failure),
                    patch("trial.cpu_times", side_effect=[sample, other]),
                ):
                    if failure:
                        with self.assertRaises(RuntimeError):
                            s.finish(verify=check)
                    else:
                        s.finish(verify=check)
                    saved = json.loads(archive.read_bytes())
                    self.assertEqual(
                        saved["status"], "excluded" if failure else "complete"
                    )
                    self.assertEqual(saved["cpu_ticks_total_busy"], sample)
                    if failure == "audit":
                        self.assertIn("injected inconsistency", saved["reason"])

    def test_recorded_window_boundary(self):
        s = Session.__new__(Session)
        s.cpu, s.sibling, s.team_cpus = 0, 1, None
        s.previous_sched = 100_000, 0
        s.previous = {"cpu0": [0, 0], "cpu1": [0, 0]}
        s.metadata = {"windows": []}
        # The admission clock alone is enough to avoid sampling.
        with (
            patch("trial.time.monotonic_ns", return_value=500_000_000),
            patch("trial.cpu_times") as times,
            patch("trial.scheduler") as sched,
        ):
            s.monitor()
        times.assert_not_called()
        sched.assert_not_called()
        self.assertEqual(s.metadata["windows"], [])
        self.assertEqual(s.previous_sched, (100_000, 0))
        # Keep the half second cutoff inclusive.
        with (
            patch("trial.time.monotonic_ns", return_value=500_100_000),
            patch("trial.cpu_times", return_value={"cpu0": [50, 48], "cpu1": [50, 0]}),
            patch("trial.scheduler", return_value=(500_100_000, 0)),
        ):
            s.monitor()
        self.assertEqual(
            [w["elapsed_ns"] for w in s.metadata["windows"]], [500_000_000]
        )

    def test_final_sample_at_boundary(self):
        s = Session.__new__(Session)
        s.cpu, s.sibling, s.team_cpus = 0, 1, None
        s.start_sched = (0, 0)
        s.before = {"cpu0": [0, 0], "cpu1": [0, 0]}
        s.save = s.check_pin = lambda: None
        # finish() goes directly to _window. Test its own cutoff too.
        for elapsed in (499_966_986, 499_999_999, 500_000_000, 500_000_001):
            s.previous, s.previous_sched = s.before, s.start_sched
            s.metadata = {"windows": [], "runs": {"a": {}}}
            with (
                self.subTest(elapsed=elapsed),
                patch(
                    "trial.cpu_times", return_value={"cpu0": [50, 49], "cpu1": [50, 0]}
                ) as cpus,
                patch("trial.scheduler", return_value=(elapsed, 0)) as sched,
            ):
                s.finish()
                self.assertEqual(s.metadata["activity"]["elapsed_ns"], elapsed)
                windows = [] if elapsed < 500_000_000 else [s.metadata["activity"]]
                self.assertEqual(s.metadata["windows"], windows)
                cpus.assert_called_once()
                sched.assert_called_once()

    def test_pinned_cpu_contention(self):
        self.assertTrue(wait_ok(wait_time((201, 3), (1, 1))))
        self.assertFalse(wait_ok(wait_time((200, 3), (1, 1))))
        self.assertFalse(wait_ok(wait_time((201, 0), (1, 1))))

    def test_load(self):
        start = {"cpu0": [120, 20], "cpu1": [120, 10], "cpu2": [120, 1]}
        end = {"cpu0": [220, 120], "cpu1": [220, 11], "cpu2": [220, 96]}
        self.assertEqual(
            activity(difference(end, start), 0, 1),
            {"ticks": 100, "foreign": 0.96, "peak": 0.95, "sibling": 0.01},
        )

    def test_each_arm_must_write_every_call(self):
        s = Session.__new__(Session)
        s.cpu, s.exploratory, s.metadata = 0, True, {"runs": {}}
        s.save = lambda: None
        s.monitor = lambda: None
        dst = Buffer(7)
        expected = b"\0\x55\xaa\xffabc"

        def attempt(fail_at, mode):
            calls = 0

            def clock(name, reps):
                nonlocal calls
                calls += 1
                if calls != fail_at:
                    dst.view[:] = expected
                elif mode == "partial":
                    dst.view[:-1] = expected[:-1]
                elif mode == "invalid":
                    dst.view[:] = expected
                    return True
                return 200000 * reps

            s.pair(
                "fake",
                11,
                "sim",
                "input",
                expected,
                dst,
                "base",
                "candidate",
                clock,
                units=7,
            )

        # Preflight, calibration, warmup, first and last timed pair.
        with patch("trial.os.sched_getaffinity", return_value={0}):
            for when in (1, 2, 3, 4, 5, 6, 7, 8, 23, 24):
                for mode, why in (
                    ("empty", "at byte 0"),
                    ("partial", "at byte 6"),
                    ("invalid", "invalid time"),
                ):
                    with (
                        self.subTest(when=when, mode=mode),
                        self.assertRaisesRegex(ValueError, why),
                    ):
                        attempt(when, mode)
            self.assertFalse(s.metadata["runs"])

    def test_pair_round_trip(self):
        # Synthetic clock; exercise the complete calibration, output check,
        # block numbering and serialization without actually timing anything.
        s = Session.__new__(Session)
        s.cpu, s.exploratory, s.metadata = 0, True, {"runs": {}}
        s.save = lambda: None
        s.monitor = lambda: None
        dst = Buffer(7)

        def measure(name, reps):
            dst.clear(1)
            return (100 if name == "base" else 50) * reps

        with (
            tempfile.TemporaryDirectory(dir="build") as tmp,
            patch("trial.os.sched_getaffinity", return_value={0}),
            patch("builtins.print"),
        ):
            s.out = Path(tmp)
            result = s.pair(
                "test",
                5,
                "sim",
                "input",
                b"\1" * 7,
                dst,
                "base",
                "new",
                measure,
                units=7,
            )
            self.assertEqual(result["median_speedup"], 2)
            with gzip.open(next(s.out.glob("*.csv.gz")), "rt") as f:
                blocks = list(csv.DictReader(f))
            self.assertEqual(len(blocks), 9)
            self.assertEqual(blocks[0]["block"], "0")
            self.assertTrue(all(int(b["candidate_ns"]) >= 150000 for b in blocks))
            with self.assertRaisesRegex(ValueError, "at byte 0"):
                s.pair(
                    "bad",
                    6,
                    "sim",
                    "input",
                    b"\0" * 7,
                    dst,
                    "base",
                    "new",
                    measure,
                    units=7,
                )


if __name__ == "__main__":
    unittest.main()
