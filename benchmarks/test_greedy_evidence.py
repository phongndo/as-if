"""Exercise checks for the archived request and its generation interval."""

import json
import unittest
from copy import deepcopy

from greedy import schedule
from greedy_check import arms
from greedy_evidence import LIMIT, ROOT, fixtures, replay, study
from greedy_inputs import ARMS
from record import load


class GreedyStudy(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = load(ROOT / "greedy-edit.tar.gz")
        cls.m = json.loads(cls.files["manifest.json"])
        cls.refs = fixtures()

    def check(self, manifest, refs=None):
        study(self.files, "edit", manifest, self.refs if refs is None else refs)

    def test_setup(self):
        self.check(self.m)
        for field, value in (
            ("revision", "0" * 40),
            ("suite", "question"),
            ("command", []),
            ("plan", "0" * 64),
            ("reference_sha256", "f" * 64),
            ("controller_cpu", 11),
            ("cpu", 6),
            ("kernel", "bogus"),
            ("schedstat", None),
            ("inference_wait", None),
            ("libraries", {}),
            ("clock", "TSC"),
            ("weights_sha256", "f" * 64),
        ):
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.check(self.m | {field: value})
        refs = deepcopy(self.refs)
        refs["edit-11"]["generated"][7] ^= 1
        with self.assertRaises(ValueError):
            self.check(self.m, refs)

    def test_both_intervals(self):
        def alter(change):
            m = deepcopy(self.m)
            s = next(iter(m["runs"].values()))
            change(s)
            with self.assertRaises(ValueError):
                self.check(m)

        alter(lambda s: s.update(input_sha256="a" * 64))
        alter(lambda s: s.update(output_sha256="b" * 64))
        alter(lambda s: s["phases_ns"].pop())
        alter(lambda s: s["phases_ns"][0].__setitem__(0, "adjust"))
        alter(lambda s: s["phases_ns"][6].__setitem__(1, 0))
        alter(lambda s: s["phases_ns"][7].__setitem__(2, -1))
        alter(lambda s: s["phases_ns"][9].__setitem__(2, s["inference_ns"][9][0]))
        alter(lambda s: s["inference_ns"][4].__setitem__(1, 10**10))
        alter(
            lambda s: s["inference_ns"][6].__setitem__(0, s["inference_ns"][6][0] + 1)
        )
        alter(lambda s: s["inference_ns"].pop())
        alter(lambda s: s["proposals"].pop("plain"))
        alter(lambda s: s["proposals"]["adjust"].pop())

    def test_rejected_ids(self):
        # A rejected guess has no effect on the output hash; verify it anyway.
        m = deepcopy(self.m)
        s = next(iter(m["runs"].values()))
        trace = s["proposals"]["adjust"]
        ids, kept = next((a, k) for a, k in trace if len(a) > k)
        ids[kept] ^= 1
        with self.assertRaises(ValueError):
            self.check(m)

    def test_all_policies(self):
        n = 0
        for label, ref in self.refs.items():
            for arm in arms(label.rsplit("-", 1)[0]):
                # Cross-check the online reader's reverse searches against
                # the independent forward search used for archival replay.
                trace = schedule(ref["prompt"], ref["generated"], ARMS[arm], LIMIT)
                trace = json.loads(json.dumps(trace))
                replay(ref, arm, trace)
                n += 1
                for bad in (
                    trace[:-1],
                    trace + trace[:1],
                    [[trace[0][0], trace[0][1] + 1], *trace[1:]],
                    [[[trace[0][0][0] + 1, *trace[0][0][1:]], trace[0][1]], *trace[1:]],
                ):
                    with (
                        self.subTest(label=label, arm=arm),
                        self.assertRaises(ValueError),
                    ):
                        replay(ref, arm, bad)
        self.assertEqual(n, 60)
