"""Negative controls for the multi-worker caller and trial protocol."""

import io
import struct
import unittest
from copy import deepcopy
from typing import Any
from unittest.mock import patch

from greedy import VOCAB, words
from record import host
from team import Request, Team, cpus, verify_team
from team_check import crop
from team_time import TEACHERS, records
from test_greedy import state
from trial import team_activity


class PoolTests(unittest.TestCase):
    def test_groups(self):
        self.assertEqual(cpus(15, 1), [15])
        self.assertEqual(cpus(15, 4), [15, 12, 13, 14])
        for primary, size in [(0, 2), (15, 0), (15, 9)]:
            with self.assertRaises(ValueError):
                cpus(primary, size)

    def test_live(self):
        team = Team(3, 2)

        def read(*entries):
            data = b"".join(struct.pack("<4Q", *e) for e in entries)
            return io.BytesIO(data).read

        a, b = (42, 3, 50, 3), (43, 2, 40, 8)
        with patch("team.os.sched_getaffinity", side_effect=lambda t: {45 - t}):
            team.observe(read(a, b), 42, 54, 3)
            self.assertEqual(team.finish()["samples"], [[54, [50, 40], [3, 8]]])
            for entries, pid, wait in [
                ((a, a), 42, 3),
                ((b, a), 43, 8),
                ((a, b), 42, 4),
                ((a, b), 41, 3),
                ((a, (44, 2, 40, 8)), 42, 3),
                ((a, (0, 2, 40, 8)), 42, 3),
            ]:
                with self.assertRaises(ValueError):
                    team.observe(read(*entries), pid, 54, wait)
        with (
            patch("team.os.sched_getaffinity", return_value={3, 2}),
            self.assertRaisesRegex(ValueError, "unpinned"),
        ):
            team.observe(read(a, b), 42, 54, 3)
        with patch("team.os.sched_getaffinity", side_effect=lambda t: {45 - t}):

            def reject(why):
                raise ValueError(why)

            timed = Team(3, 2, reject)
            with self.assertRaisesRegex(
                ValueError, "CPU 2: inference CPU contention in window"
            ):
                timed.observe(read(a, (43, 2, 40, 6_000_000)), 42, 500_000_000, 3)

    def test_host(self):
        counts = {f"cpu{n}": [100, b] for n, b in enumerate([100, 93, 2, 5, 13, 15])}
        load = team_activity(counts, [0, 1], [2, 3])
        self.assertEqual(
            (load["foreign"], load["peak"], load["sibling"]), (0.35, 0.15, 0.05)
        )
        load.update(elapsed_ns=1_000_000_000, wait_ns=0)
        m = dict(
            status="complete",
            revision="a" * 40,
            changes="",
            exploratory=False,
            cpu=0,
            controller_cpu=4,
            team_cpus=[0, 1],
            team_siblings=[2, 3],
            windows=[load],
            activity=load,
            schedstat="thread-self",
            cpu_ticks_total_busy=counts,
            **{"topology/thread_siblings_list": "0,2"},
        )
        host(m)
        for bad in (
            {"controller_cpu": 3},
            {"team_siblings": [2, 2]},
            {"team_cpus": [0, 3]},
            {"activity": load | {"sibling": 0.02}},
            {"windows": [load | {"foreign": 0}]},
            {"cpu_ticks_total_busy": counts | {"cpu3": [100, 6]}},
            {"cpu_ticks_total_busy": counts | {"cpu5": [100, 31]}},
            {"cpu_ticks_total_busy": counts | {"cpu0": [0, 0]}},
        ):
            with self.assertRaises(ValueError):
                host(m | bad)

    def test_secondary(self):
        samples: list[Any] = [
            [10_000_000 + i, [10_000_000, 9_000_000], [0, 0]] for i in range(66)
        ]
        stats: dict[str, Any] = {
            "pool": {"cpus": [3, 2], "tids": [100, 101], "samples": samples},
            "repetitions": 1,
            "inference_ns": [[e, 0] for e, _, _ in samples],
        }
        rows = [
            {"first": "old", "baseline_ns": str(s[0]), "candidate_ns": str(t[0])}
            for s, t in zip(samples[6::2], samples[7::2], strict=True)
        ]

        def check(s):
            verify_team(s, rows, ("old", "new"), [3, 2])

        check(stats)
        for field, value in [
            ("tids", [100, 100]),
            ("cpus", [2, 3]),
            ("samples", samples[:-1]),
        ]:
            with self.assertRaises(ValueError):
                check(stats | {"pool": stats["pool"] | {field: value}})
        for i, j, k, value in [
            (0, 2, 1, 5_100_000),
            (65, 2, 1, 6_700_000),
            (42, 2, 0, 1),
            (5, 1, 1, -1),
            (3, 1, 0, False),
        ]:
            bad = deepcopy(stats)
            bad["pool"]["samples"][i][j][k] = value
            with self.assertRaises(ValueError):
                check(bad)
        with self.assertRaisesRegex(ValueError, "no worker"):
            check(
                stats
                | {
                    "pool": stats["pool"]
                    | {"samples": [[t, [r[0], 0], w] for t, r, w in samples]}
                }
            )

    def test_reference(self):
        for i in (1, 3, 7):
            self.assertEqual(crop(state(7), 7, i), state(i))
        for invalid in (0, 8):
            with self.assertRaises(ValueError):
                crop(state(7), 7, invalid)
        raw = words([1, 2, 3])
        for r in [
            Request(raw, 0, True),
            Request(raw, 4, True),
            Request(raw[:-1], 1, False),
            Request(words([VOCAB]), 1, True),
            Request(raw * 44, 3, True),
        ]:
            with self.assertRaises(ValueError):
                r.source()
        q = Request(raw, 2, False)
        self.assertEqual(q.source(), words([0, 2, 1, 1, 2, 3]))
        self.assertEqual(q.rows, 2)

    def test_serial_hashes(self):
        import json

        from greedy_check import key
        from greedy_inputs import SEEDS
        from record import load
        from tiles_evidence import ROOT

        refs = records()
        tables = {
            "prefill": "repro",
            "odd": "odd",
            "mixed": "combo",
            "decode": "decode",
            "full": "serial",
        }
        self.assertEqual(set(tables), set(TEACHERS))
        for group, name in tables.items():
            meta = load(ROOT / f"tiles-{name}.tar.gz")["manifest.json"]
            for trial in json.loads(meta)["runs"].values():
                self.assertEqual(
                    trial["output_sha256"], refs[key(group, trial["seed"])]["scores"]
                )
        for seed in SEEDS:
            a, b = (refs[key(group, seed)] for group in ("prefill", "full"))
            self.assertEqual(a["kv"], b["kv"])
            self.assertNotEqual(a["scores"], b["scores"])
