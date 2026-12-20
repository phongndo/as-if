"""Negative controls for the inference timing protocol."""

import io
import struct
import unittest
from copy import deepcopy
from typing import Any
from unittest.mock import patch

from inference_wait import InferenceWait, verify_samples
from llama import driver
from trial import Session


class InferenceTests(unittest.TestCase):
    def setUp(self):
        self.stats: dict[str, Any] = {
            "inference_ns": [[10_000_000 + i, 0] for i in range(66)],
            "repetitions": 1,
        }
        self.rows = []
        for i in range(30):
            a, b = 10_000_006 + 2 * i, 10_000_007 + 2 * i
            self.rows.append(
                {
                    "baseline_ns": str(a if i % 2 else b),
                    "candidate_ns": str(b if i % 2 else a),
                    "first": "base" if i % 2 else "new",
                }
            )

    def validate(self, stats):
        verify_samples(stats, self.rows, ["base", "new"])

    def test_csv_and_counters(self):
        self.validate(self.stats)
        for i, sample in [
            (0, [-1, 0]),
            (1, [10, -1]),
            (2, [499999, 0]),
            (3, [500000, True]),
            (6, [10_000_007, 0]),
            (65, [1, 0]),
        ]:
            with self.subTest(i=i), self.assertRaises(ValueError):
                stats = deepcopy(self.stats)
                stats["inference_ns"][i] = sample
                self.validate(stats)
        with self.assertRaisesRegex(ValueError, "66"):
            self.validate(self.stats | {"repetitions": 2})
        with self.assertRaisesRegex(ValueError, "66"):
            self.validate(
                self.stats | {"inference_ns": self.stats["inference_ns"][:-1]}
            )
        self.rows[0]["first"] = "unknown"
        with self.assertRaisesRegex(ValueError, "unknown"):
            self.validate(self.stats)

    def test_windows_and_short_comparisons(self):
        def reject(reason):
            raise ValueError(reason)

        w = InferenceWait(0, reject)
        w.sample(500_000_000, 5_000_000)
        self.assertEqual(w.finish(), [[500_000_000, 5_000_000]])
        with self.assertRaisesRegex(ValueError, "window"):
            w.sample(500_000_000, 5_000_001)
        short = InferenceWait(0, reject)
        short.sample(1000, 11)
        with self.assertRaisesRegex(ValueError, "comparison"):
            short.finish()
        # The first window can fail while the cumulative fraction passes.
        self.stats["inference_ns"][0][1] = 5_100_000
        with self.assertRaisesRegex(ValueError, "window"):
            self.validate(self.stats)
        self.stats["inference_ns"][0][1] = 0
        self.stats["inference_ns"][-1][1] = 7_000_000
        with self.assertRaisesRegex(ValueError, "comparison"):
            self.validate(self.stats)

    def test_drain_before_reject(self):
        for monitored in (False, True):
            data = b"\xff" * (49152 * 4 * 3)
            reply = (
                struct.pack("=I", 49152) + bytes(12) + struct.pack("=Q", 500_000_000)
            )
            if monitored:
                reply += struct.pack("=Q", 5_000_001)

            with patch("llama.subprocess.Popen") as popen:
                proc = popen.return_value.__enter__.return_value
                proc.stdout = io.BytesIO(reply + data)
                proc.stdin = io.BytesIO()
                proc.wait.return_value = 0

                def reject(why, proc=proc):
                    self.assertEqual(proc.stdout.read(), b"")
                    raise ValueError(why)

                watch = InferenceWait(11, reject) if monitored else None
                with driver("test", 2, 1, 29, all_logits=True, watch=watch) as (
                    ids,
                    run,
                ):
                    self.assertEqual(ids, bytes(12))
                    if monitored:
                        self.assertEqual(
                            popen.call_args.args[0][:3], ["taskset", "-c", "11"]
                        )
                        self.assertEqual(popen.call_args.args[0][-1], "11")
                        with self.assertRaisesRegex(ValueError, "contention"):
                            run("N")
                    else:
                        self.assertEqual(popen.call_args.args[0][-1], "29")
                        self.assertEqual(run("N"), (500_000_000, data))
                    self.assertEqual(proc.stdin.getvalue(), b"N")
                proc.wait.assert_called_once()

    def test_separate_controller(self):
        s = Session.__new__(Session)
        s.cpu, s.metadata = 11, {"controller_cpu": 6}
        s.save = lambda: None
        with patch("trial.os.sched_getaffinity", return_value={6}):
            s.check_pin()
        with (
            patch("trial.os.sched_getaffinity", return_value={11}),
            self.assertRaisesRegex(RuntimeError, "lost CPU pin"),
        ):
            s.check_pin()
        self.assertEqual(s.metadata["status"], "excluded")
