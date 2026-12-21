"""Corrupt the Q4 study below its outer archive hash."""

import json
import unittest

from columns_evidence import TRIALS, load, replay
from paired_evidence import plausible_ticks


class ColumnTests(unittest.TestCase):
    def test_timing_exclusions(self):
        # Both early runs passed the generic session gate. On two
        # different off-core CPUs cumulative ticks missed the tighter test.
        for elapsed in (46_756_909_813, 46_757_546_655):
            self.assertFalse(plausible_ticks(4667, elapsed))
            self.assertTrue(plausible_ticks(4668, elapsed))

    def test_model_and_payload(self):
        plan = TRIALS[0]
        files = load(plan.path)
        m = json.loads(files["manifest.json"])
        for k, v in (
            ("model", "0" * 64),
            ("projection_bytes", {"raw": 0, "packed": 84_049_920}),
            ("projection_bytes", {"raw": 84_049_920, "packed": 84_049_920.0}),
            ("artifacts", {}),
            ("libraries", {}),
        ):
            with self.subTest(k=k, v=v), self.assertRaises(ValueError):
                replay(plan, files | {"manifest.json": json.dumps(m | {k: v}).encode()})

    def test_continuation(self):
        plan = TRIALS[1]
        files = load(plan.path)
        name = plan.layout + "-decode-rows-vs-guarded-s11"
        for edit in ("omit", "wrong prefix", "wrong trace", "work"):
            m = json.loads(files["manifest.json"])
            subset = dict(files)
            row = m["runs"][name]
            key = name + ".csv"
            if edit == "omit":
                del m["runs"][name], subset[key]
            elif edit == "wrong prefix":
                row["input_sha256"] = m["runs"][name.replace("11", "29")][
                    "input_sha256"
                ]
            elif edit == "wrong trace":
                # Make every byte hash agree with the forged output.
                wrong = "0" * 64
                subset[key] = subset[key].replace(
                    row["output_sha256"].encode(), wrong.encode()
                )
                row["output_sha256"] = wrong
            else:
                row["repetitions"] = 2
                subset[key] = subset[key].replace(b",1\r\n", b",2\r\n")
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                replay(plan, subset | {"manifest.json": json.dumps(m).encode()})
