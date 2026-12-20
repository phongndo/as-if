"""Mutations of the multicore captures, after the file integrity check."""

import json
import unittest
from copy import deepcopy

from record import host, load
from team_evidence import ROOT, fixtures, records, study


class TeamStudy(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.teachers = records()
        cls.greedy = fixtures()
        cls.files = {q: load(ROOT / f"team-{q}.tar.gz") for q in ("repro", "edit8")}
        cls.manifests = {
            q: json.loads(f["manifest.json"]) for q, f in cls.files.items()
        }

    def check(self, suite, m):
        host(m)
        study(self.files[suite], suite, m, self.teachers, self.greedy)

    def test_identity(self):
        m = self.manifests["repro"]
        self.check("repro", m)
        for k, other in [
            ("revision", "a" * 40),
            ("suite", "direct"),
            ("command", []),
            ("changes", "M pool.c"),
            ("team_cpus", [15, 13, 12, 14]),
            ("team_siblings", [31, 29, 28, 30]),
            ("controller_cpu", 7),
            ("controller_cache", "8-15,24-31"),
            ("hardware", {"microcode": "0"}),
            ("kernel", "6.18"),
            ("clock", "TSC"),
            ("inference_wait", "thread-self"),
            ("plan", "b" * 64),
            ("libraries", {}),
            ("weights_sha256", "c" * 64),
            ("reference_sha256", "d" * 64),
            ("greedy_sha256", "e" * 64),
        ]:
            with self.subTest(k=k), self.assertRaises(ValueError):
                self.check("repro", m | {k: other})
        with self.assertRaises(ValueError):
            self.check("repro", m | {"runs": dict(reversed(list(m["runs"].items())))})

    def test_activity(self):
        m = self.manifests["repro"]
        for op in (
            lambda x: x["windows"].append(x["windows"][0]),
            lambda x: x["windows"][0].update(elapsed_ns=400_000_000),
            lambda x: x["windows"][0]["ticks_by_cpu"]["cpu29"].__setitem__(1, 20),
            lambda x: x["activity"].update(wait_ns=0, elapsed_ns=500_000_000),
            lambda x: x["cpu_ticks_total_busy"]["cpu12"].__setitem__(1, 0),
        ):
            bad = deepcopy(m)
            op(bad)
            with self.assertRaises(ValueError):
                self.check("repro", bad)

    def test_records(self):
        for q in self.files:
            m = self.manifests[q]
            self.check(q, m)
            for op in (
                lambda s: s.update(input_sha256="0" * 64),
                lambda s: s.update(output_sha256="1" * 64),
                lambda s: s["pool"]["tids"].pop(),
                lambda s: s["pool"]["cpus"].reverse(),
                lambda s: s["pool"]["samples"][12][1].pop(),
                lambda s: s["pool"]["samples"][-1][2].__setitem__(-1, 10**10),
                lambda s: s["pool"]["samples"].reverse(),
                lambda s: s["inference_ns"][6].__setitem__(0, 100),
                lambda s: s.update(phases_ns=[]),
            ):
                bad = deepcopy(m)
                op(next(iter(bad["runs"].values())))
                with self.subTest(suite=q), self.assertRaises(ValueError):
                    self.check(q, bad)

    def test_drafts(self):
        for field in ("id", "cut", "phase"):
            m = deepcopy(self.manifests["edit8"])
            s = next(iter(m["runs"].values()))
            trace = s["proposals"]["adjust"]
            offer = next(p for p in trace if p[1] < len(p[0]))
            if field == "id":
                offer[0][offer[1]] ^= 1
            elif field == "cut":
                offer[1] += 1
            else:
                s["phases_ns"][13][2] = s["inference_ns"][13][0]
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.check("edit8", m)
