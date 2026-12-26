"""Faults for the portfolio reader. Keep the archived bytes and Markdown intact."""

import unittest
import zlib
from fractions import Fraction

if __package__:
    from . import portfolio as p
else:
    import portfolio as p


class Portfolio(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = p.sources(p.ROOT)
        cls.panels = p.replay(cls.files)
        cls.text = p.PAGE.read_text()

    def test_published(self):
        self.assertEqual(
            p.check(self.text, self.files, self.panels),
            "portfolio cpu_pairs=72 paired_blocks=13860 archives=47 T4=4",
        )

    def test_bad_statements(self):
        # Several substituted numbers are genuine results from a different arm.
        for old, new, reason in (
            (
                "lost to the earlier patch",
                "beat the earlier patch",
                "ndimage-linked.md ranking",
            ),
            ("no model measured", "model speedup", "whole-call evidence"),
            ("77.1–84.2", "77.4–84.8", "ordered/d0-tile8-vs-optimized expected"),
            (
                "0.883–0.891",
                "1.581–1.591",
                "bfone-hot/4096-zen_dual-vs-zen_clean expected",
            ),
            ("Same, 257, offset", "Same, 257, aligned", "row or source"),
            (
                "1.00007–1.00079",
                "1.0001–1.0008",
                "detector/wheel-vs-sorted_forward_fma expected",
            ),
            ("69/180", "69/90", "detector/wheel-vs-sorted_forward_fma expected"),
            (
                "69.4–76.1 → 68.7–75.3 µs",
                "69.4–76.1 → 68.7–75.3 ms",
                "image-forward_floor-vs-forward_fma expected",
            ),
            ("171.8–174.9", "90.4–91.4", "nvqd/up-hot-raw-vs-x86 expected"),
            (
                "unmeasured | — | —",
                "0.0 | 0.0 | 0/180",
                "up-pack-ggml-vs-pack expected",
            ),
            ("136 of 180", "1136 of 180", "missing '136 of 180"),
            ("222 of 360", "222 of 180", "missing '222 of 360"),
            ("1.020–1.040×", "1.038–1.052×", "missing 'last ten"),
            ("3.000–3.416×", "3.166–3.416×", "quotient ranking"),
            (
                "over tiles on captured calls",
                "over ggml on captured calls",
                "serial result ranking",
            ),
            ("No caller measured", "Model speedup", "whole-call evidence"),
            (
                "1.024–1.036× prefill and 0.992–0.998× decode",
                "1.339–1.343× prefill and 1.024–1.036× decode",
                "whole-call evidence",
            ),
            (
                "Detector ratio 1.00007–1.00079×",
                "Detector ratio 1.328–1.354×",
                "whole-call evidence",
            ),
            ("0/62 vectors enclosed", "62/62 vectors enclosed", "whole-call evidence"),
            ("0.2496–0.2535", "0.249–0.257", "four-chain seed medians"),
            ("1.244 | 13/90", "1.218 | 13/90", "force/40960x128 expected"),
            ("90 shuffled blocks", "30 shuffled blocks", "force pooling"),
            ("39.43–39.46", "4.36–4.41", "projection batches"),
            ("8.585 s", "7.168 ms", "packing or upload"),
            ("root-literal.tar.gz", "root-dynamic.tar.gz", "evidence links"),
            (
                "[main](../benchmarks/evidence/ordered.tar.gz)",
                "[alt](../benchmarks/evidence/ordered.tar.gz)",
                "layout label",
            ),
        ):
            with self.subTest(old=old, new=new):
                self.assertIn(old, self.text)
                with self.assertRaisesRegex(ValueError, reason):
                    p.check(self.text.replace(old, new, 1), self.files, self.panels)

    def test_missing_or_extra_row(self):
        row = next(
            line for line in self.text.splitlines(True) if "GCC → pass, 16" in line
        )
        for copies in (0, 2):
            with (
                self.subTest(copies=copies),
                self.assertRaisesRegex(ValueError, "row or source"),
            ):
                p.check(self.text.replace(row, row * copies), self.files, self.panels)

    def test_pairing_and_ties(self):
        # Medians of the times are 3 and 2, but the paired median is 1.
        cell = p.paired(
            [(Fraction(a), Fraction(b)) for a, b in ((1, 2), (3, 3), (3, 1))]
        )
        self.assertEqual((cell.baseline, cell.candidate, cell.ratio), (3, 2, 1))
        self.assertEqual(p.losses((cell,)), 1)

    def test_archives_are_bound_to_paths(self):
        main, alt = self.files["xp-clang"], self.files["xp-clang-alt"]
        with self.assertRaisesRegex(ValueError, "source digest"):
            p.replay(self.files | {"xp-clang": alt, "xp-clang-alt": main})
        missing = self.files.copy()
        del missing["xp-gcc"]
        with self.assertRaisesRegex(ValueError, "source inventory"):
            p.replay(missing)

    def test_cpu_raw_blocks(self):
        meta, rows = p.archive(self.files["ordered"])
        key = "ordered-d0-stock-vs-optimized-s11"
        run = meta["runs"][key]
        raw = rows[key + ".csv"]
        fields = raw.splitlines(keepends=True)
        for replacement, metadata, why in (
            (fields[:-1], run, "incomplete pairing"),
            (fields[:2] + fields[1:2] + fields[3:], run, "block 1"),
            (fields, run | {"units": 1}, "units"),
            (fields, run | {"seed": 29}, "seed"),
            (fields, run | {"output_sha256": "0" * 64}, "block 0"),
            (fields, run | {"median_speedup": 1.0}, "median_speedup"),
        ):
            with self.subTest(why=why), self.assertRaisesRegex(ValueError, why):
                p.cpu_cell(
                    "ordered/d0-stock-vs-optimized",
                    1081344,
                    11,
                    metadata,
                    b"".join(replacement),
                )

    def test_layout_identity(self):
        archives = {k: p.archive(self.files[k]) for k in ("mean", "mean-alt")}
        meta, _ = archives["mean-alt"]
        k = "mean-alt-d0-ggml-vs-guarded-s47"
        query = "mean/d0-ggml-vs-guarded"
        meta["runs"][k]["input_sha256"] = "a" * 64
        with self.assertRaisesRegex(ValueError, "fixture mismatch"):
            p.cpu_panel(archives, query, 1081344)
        del meta["runs"][k]
        with self.assertRaisesRegex(ValueError, "missing or repeated layout"):
            p.cpu_panel(archives, query, 1081344)

    def test_device_schedule(self):
        raw = zlib.decompress(self.files["cubic/asif-cubic-times.00"])
        lines = raw.splitlines(keepends=True)
        for data, why in (
            (lines[:1] + lines[2:], "device schedule"),
            (lines + [lines[-1]], "extra device rows"),
            (
                [lines[0], lines[1], lines[1].replace(b",-5,0,", b",-5,1,")]
                + lines[3:],
                "device arm",
            ),
            (
                [lines[0], lines[1].replace(b",67108864,", b",1,")] + lines[2:],
                "work count",
            ),
        ):
            with self.subTest(why=why), self.assertRaisesRegex(ValueError, why):
                p.device_trials("cubic", b"".join(data))
        trials = p.device_trials("cubic", raw)
        self.assertEqual(len(trials["four"][11]), 30)
        self.assertEqual(len(self.panels["force/40960x128"]), 1)
        self.assertEqual(len(self.panels["cubic/four/final"]), 3)

    def test_projection_setup(self):
        # Smaller correctness fixtures have their own setup figures in this log.
        log = self.files[p.LOG].decode()
        times = self.files["projection/t4.csv"]
        with self.assertRaisesRegex(ValueError, "measured packing run"):
            p.projection_setup(
                log.replace("input 151936 4096 16", "input 151936 4096 8"), times
            )
        with self.assertRaisesRegex(ValueError, "timing commitment"):
            p.projection_setup(log, times[:-1])


if __name__ == "__main__":
    unittest.main()
