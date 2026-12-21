"""A successful generic timing archive can still fail the study protocol."""

import json
import struct
import unittest
from pathlib import Path

import direct_x86_evidence as evidence
import paired_evidence
import record


class DirectX86(unittest.TestCase):
    def test_subnormal_density(self):
        for seed, count in ((11, 3), (29, 3), (47, 2)):
            for case, expected in (
                ("hot", 0),
                ("rare", count),
                ("eighth", 512),
                ("tiny", 4096),
            ):
                xs = list(evidence.inputs(case, 4096, seed))
                self.assertEqual(len(xs), 4096)
                self.assertTrue(all(0 < x < 0x7F800000 for x in xs))
                tiny = [i for i, x in enumerate(xs) if x < 1 << 23]
                self.assertEqual(len(tiny), expected)
                if case == "eighth":
                    self.assertEqual(tiny, list(range(0, 4096, 8)))

    def test_substituted_workload(self):
        plan = evidence.TRIALS["dx-lifts"]
        files = record.load(evidence.ROOT / "dx-lifts.tar.gz")
        m = json.loads(files["manifest.json"])
        runs = m["runs"]
        for key, stats in runs.items():
            if "-eighth-" in key:
                wrong = runs[key.replace("-eighth-", "-tiny-")]
                for field in ("input_sha256", "output_sha256"):
                    stats[field] = wrong[field]
        with self.assertRaisesRegex(ValueError, "oracle input"):
            evidence.study(plan, files | {"manifest.json": json.dumps(m).encode()})

    def test_rejected_session(self):
        path = Path(__file__).with_name("evidence") / "direct-x86.tar.gz"
        files = record.load(path)
        m = json.loads(files["manifest.json"], object_pairs_hook=record.unique_fields)
        self.assertEqual(m["status"], "complete")
        self.assertEqual(m["activity"]["elapsed_ns"], 103307053449)
        self.assertEqual(m["cpu_ticks_total_busy"]["cpu2"], [10322, 121])
        self.assertEqual(m["cpu_ticks_total_busy"]["cpu21"], [10322, 19])
        with self.assertRaisesRegex(ValueError, "invalid CPU ticks"):
            paired_evidence.counters(m)

    def test_repeat_rejection(self):
        files = record.load(evidence.ROOT / "dx8-core.rejected1.tar.gz")
        m = json.loads(files["manifest.json"])
        self.assertEqual(m["status"], "excluded")
        self.assertEqual(m["reason"], "invalid CPU ticks")
        self.assertEqual(m["cpu_ticks_total_busy"]["cpu30"], [2468, 4])
        with self.assertRaisesRegex(ValueError, "invalid CPU ticks"):
            paired_evidence.counters(m)
        with self.assertRaises(ValueError):
            evidence.study(evidence.TRIALS["dx8-core"], files)

    def test_layout_and_design(self):
        plan = evidence.TRIALS["dx16-core"]
        files = record.load(evidence.ROOT / "dx16-core.tar.gz")
        with self.assertRaisesRegex(ValueError, "unexpected command"):
            evidence.study(evidence.TRIALS["dx16-core-alt"], files)
        for fault in ("drop", "units", "order", "hash", "object", "cpu"):
            m = json.loads(files["manifest.json"])
            runs = m["runs"]
            first = next(iter(runs))
            if fault == "drop":
                del runs[first]
            elif fault == "units":
                runs[first]["units"] *= 16
            elif fault == "order":
                runs[first] = runs.pop(first)
            elif fault == "hash":
                runs[first]["output_sha256"] = "0" * 64
            elif fault == "object":
                m["artifacts"]["dx16-unscaled.o"] = "0" * 64
            elif fault == "cpu":
                m["observed_cpus"].pop()
            with self.subTest(fault=fault), self.assertRaises(ValueError):
                evidence.study(plan, files | {"manifest.json": json.dumps(m).encode()})

    def test_last_block(self):
        plan = evidence.TRIALS["dx16-core"]
        files = record.load(evidence.ROOT / "dx16-core.tar.gz")
        name = next(evidence.schedule(plan))[0] + ".csv"
        files[name] = files[name].rsplit(b"\n", 2)[0] + b"\n"
        with self.assertRaisesRegex(ValueError, "block count"):
            evidence.study(plan, files)

    def test_force_and_recurrence(self):
        # The diagonal contributes exactly zero. For separation 2^-6
        # the squared distance is 2^-11, including softening.
        from direct_x86_reference import force, words

        n = 1 << 25
        v = [0, n // 64, 0, 0, 0, 0, n, n]
        out, scale = force(v, 2)
        self.assertEqual(scale, 131)
        self.assertEqual(out[0], -out[1])
        self.assertEqual(out[2:], [0] * 4)
        self.assertEqual(struct.pack("<f", out[0] * 2.0**-scale).hex(), "f204b544")
        # 1 / sqrt(1+3) = 1/2. The next group then gives 1 / sqrt(1) = 1.
        self.assertEqual(
            words([3.0] * 16 + [0.5] * 16, 32, "depend"),
            struct.pack("<16f", *([1.0] * 16)),
        )
