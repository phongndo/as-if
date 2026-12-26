"""Attack both comparison counts and their interpretation, before the file pin."""

import json
import re
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import second_domain as domain
import second_midpoints as exact
import second_record as record
import second_run as run


class Domain(unittest.TestCase):
    def test_poles_and_edges(self):
        for name, special, nan in (
            ("sincf", 1778384898, 16777214),
            ("trigammaf", 889192451, 16777214),
            ("digammaf", 8388611, 897581054),
            ("y0f", 35, 2155872222),
            ("erfinvf", 68, 2164260798),
            ("lambert_w0f", 18, 1103340862),
        ):
            self.assertEqual(domain.predict(name), (special, nan), name)
        self.assertEqual(
            tuple(map(sum, zip(*(domain.predict(n) for n in run.NAMES), strict=True))),
            (2675966970, 44791210400),
        )

    def test_required_single_word_checks(self):
        self.assertEqual(domain.forced_formula("sincf"), 83886080)
        self.assertEqual(domain.forced_formula("trigammaf"), 41943071)
        self.assertEqual(domain.forced_formula("digammaf"), 41943071)
        self.assertEqual(sum(map(domain.forced_formula, run.NAMES)), 167774566)

    def test_rounding_cells(self):
        # A sign difference can matter even at zero. The two smallest
        # nonzero magnitudes lie on opposite sides of the first midpoint.
        for x, y in (
            (1, 0),
            (0x80000001, 0x80000001),
            (0xBF800000, 0xBF800000),
        ):
            value = exact.result("sqrt1pm1f", x)
            self.assertEqual(exact.nearest(value), y)
            self.assertTrue(exact.compare(value, y)[2])
            self.assertFalse(exact.compare(value, y ^ domain.SIGN)[2])
        for sign in (0, domain.SIGN):
            v = exact.result("hypot1f", run.TIE[1] | sign)
            self.assertEqual(exact.compare(v, 0x45000000), (1, 0, 1))
            self.assertEqual(exact.compare(v, 0x45000001), (0, -1, 0))

    def test_sample(self):
        self.assertEqual(len(domain.WORDS), 20000)
        self.assertEqual({w >> 23 for w in domain.WORDS}, set(range(512)))
        self.assertEqual(sum((w & 0x7FFFFFFF) > domain.INF for w in domain.WORDS), 72)
        for name in run.BESSEL:
            special, wave = domain.opportunities(name)
            self.assertEqual(len(wave), 8121 if name.startswith("j") else 4003)
            self.assertTrue(special.isdisjoint(wave))

    def test_diagnostic_position(self):
        clean = "checked=1 wrong=0 unresolved=0\n"
        bad = "sigmoidf 00000000 got=3f000001 want=3f000000\nchecked=1 wrong=1 unresolved=0\n"
        block = (
            "sigmoidf inputs=65536 wrong=1 unresolved=0 signaling=0 formula=1 nodes=18"
            " special=0 nan_block=0 polynomial=65535 extreme=0 wave=0"
            " boundaries=0 rejected=0 ties=0 tie_positive=0 tie_negative=0\n"
        )
        with (
            patch.object(run, "fixed_cases", return_value={"sigmoidf": [0]}),
            patch.object(
                run,
                "execute",
                side_effect=[
                    (clean, ""),
                    (bad, ""),
                    (block, "sigmoidf x=00000001 got=3f000001 want=3f000000\n"),
                ],
            ),
            self.assertRaisesRegex(ValueError, "wrong position"),
        ):
            run.controls(run.PROGRAM, "sigmoidf")


class Comparison(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.clean = json.loads(record.RECORD.read_bytes())
        cls.first = cls.clean["sweeps"][0]
        cls.assert_totals = record.verify(cls.clean)

    def reject(self, field, value, match=None):
        with (
            self.subTest(field=field),
            self.assertRaisesRegex(ValueError, match or "."),
        ):
            record.verify(self.clean | {field: value})

    def change(self, field, row, *, i=0, match=None):
        rows = self.clean[field].copy()
        self.assertNotEqual(rows[i], row)
        rows[i] = row
        self.reject(field, rows, match)

    def test_total(self):
        totals = self.assert_totals
        self.assertEqual(totals["inputs"], 64 << 32)
        self.assertEqual(totals["special"], 2675966970)
        self.assertEqual(totals["nan_block"], 44791210400)
        self.assertEqual(sum(totals[k] for k in run.ROUTES), 64 << 32)

    def test_identity(self):
        for key, value in (
            ("jobs", True),
            ("jobs", 0),
            ("jobs", 257),
            ("revision", "HEAD"),
            ("compiler", ""),
            ("cxx", "other"),
            ("mpfr", "4"),
            ("cpu", ""),
            ("started", self.clean["finished"]),
            ("sources", {}),
            ("binaries", {}),
            ("extra", 0),
        ):
            self.reject(key, value)
        for key in self.clean["sources"]:
            self.assertFalse(Path(key).is_absolute())
            self.reject(
                "sources", self.clean["sources"] | {key: "0" * 64}, "changed sources"
            )
        for i in range(2):
            bad = [words.copy() for words in self.clean["build"]]
            bad[i].insert(-2, "-ffast-math")
            self.reject("build", bad, "build flags")

    def test_controls(self):
        self.reject("corpus", float(self.clean["corpus"]))
        self.reject("corpus", self.clean["corpus"] - 1)
        self.reject("corpus_sha256", "0" * 64)
        self.reject("faults", {})
        planted = self.clean["planted"]
        self.reject("planted", dict.fromkeys(planted, len(run.WORDS)))
        self.reject("planted", planted | {"hypot1f": planted["hypot1f"] - 1})
        self.reject("planted", planted | {"sigmoidf": float(planted["sigmoidf"])})
        for key in ("sweeps", "margins"):
            rows = self.clean[key]
            self.reject(key, rows[1:])
            self.reject(key, [rows[1], rows[0], *rows[2:]])
            self.reject(key, rows + [rows[-1]])

    def test_fields(self):
        for field in ("wrong", "unresolved", "signaling"):
            for edit in (f"{field}=1", f"{field}=1 {field}=0", f"{field}=00"):
                self.change("sweeps", self.first.replace(f"{field}=0", edit))
        for bad in (
            self.first + " unknown=0",
            self.first.replace(" inputs=4", " inputs=3"),
            re.sub(r"nodes=\d+", "nodes=0", self.first),
            re.sub(r"formula=\d+", "formula=4294967297", self.first),
            re.sub(r"polynomial=\d+", "polynomial=0", self.first),
        ):
            self.change("sweeps", bad)

    def test_balanced_forgery(self):
        # Preserve the total number of decisions, while passing off an
        # additional special case as a high-precision formula evaluation.
        counts = run.tally("sigmoidf", self.first)
        wrong = self.first
        for field, delta in (("special", 1), ("formula", -1)):
            wrong = wrong.replace(
                f"{field}={counts[field]}", f"{field}={counts[field] + delta}"
            )
        run.tally("sigmoidf", wrong)
        self.change("sweeps", wrong, match="domain prediction")

        # Keep every input accounted for, but invent impossible routes.
        self.change(
            "sweeps", re.sub(r"nodes=\d+", "nodes=1", self.first), match="routes"
        )
        for name in run.BESSEL:
            i = run.NAMES.index(name)
            row = self.clean["sweeps"][i]
            counts = run.tally(name, row)
            excess = 1 + (domain.INF - domain.INTEGRAL) * (
                2 if name.startswith("j") else 1
            )
            other = counts["polynomial"] + counts["wave"] - excess
            row = re.sub(r"wave=\d+", f"wave={excess}", row)
            row = re.sub(r"polynomial=\d+", f"polynomial={other}", row)
            self.change("sweeps", row, i=i, match="Bessel tail")

    def test_minimum_formula(self):
        i = run.NAMES.index("sincf")
        row = self.clean["sweeps"][i]
        counts = run.tally("sincf", row)
        fewer = domain.forced_formula("sincf") - 1
        poly = counts["polynomial"] + counts["formula"] - fewer
        row = re.sub(r"formula=\d+", f"formula={fewer}", row)
        row = re.sub(r"polynomial=\d+", f"polynomial={poly}", row)
        self.change("sweeps", row, i=i, match="formula count")

    def test_midpoint_records(self):
        for k in run.PANEL:
            self.reject("panel", run.PANEL | {k: float(run.PANEL[k])})
        i = run.NAMES.index("hypot1f")
        row = self.clean["sweeps"][i]
        for field in run.BOUNDARY_FIELDS:
            new = re.sub(rf"{field}=\d+", f"{field}=1", row)
            self.change("sweeps", new, i=i)
        i = run.NAMES.index("softsignf")
        row = self.clean["sweeps"][i]
        poly = run.tally("softsignf", row)["polynomial"]
        row = re.sub(r"polynomial=\d+", f"polynomial={poly - 32}", row)
        self.change("sweeps", row.replace("extreme=0", "extreme=32"), i=i)
        margin = self.clean["margins"][i]
        self.change(
            "margins", re.sub(r"precision_delta=\d+", "precision_delta=1", margin), i=i
        )

    def test_candidate(self):
        row = self.first
        self.change("sweeps", row.replace("quiet=1", "quiet=2"), match="raw comparison")
        header, _, raw = row.partition("raw=")
        for i in range(64):
            start = i * 16
            wrong = (
                raw[:start]
                + f"{int(raw[start : start + 16], 16) ^ 1:016x}"
                + raw[start + 16 :]
            )
            self.change("sweeps", header + "raw=" + wrong, match="raw comparison")

    def test_margins(self):
        row = self.clean["margins"][0]
        for edit in (
            row.replace("samples=20000", "samples=0"),
            re.sub(r"words=\w+", "words=0000000000000000", row),
            re.sub(r"ordered=\w+", "ordered=0000000000000000", row),
            re.sub(r"polynomial=\d+,", "polynomial=0,", row),
            re.sub(r"(polynomial=\d+,)[^,]+", r"\g<1>0x1.0000000000001p-1", row),
            re.sub(r"(precision_delta=\d+,)[^,]+", r"\g<1>nan", row),
            re.sub(r"(polynomial=\d+,[^,]+,)\w+", r"\g<1>00000000", row),
            row.replace("wave=0,0x0p+0,00000000", "wave=0,0x1p-4,00000000"),
        ):
            self.change("margins", edit)
        i = run.NAMES.index("j0f")
        row = self.clean["margins"][i]
        ordinary = next(w for w in domain.WORDS if 0 < w < domain.ONE)
        self.change(
            "margins", row[:-8] + f"{ordinary:08x}", i=i, match="wrong margin route"
        )

    def test_duplicate_keys(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "bad.json"
            p.write_bytes(b'{"jobs":0,' + record.RECORD.read_bytes()[1:])
            with self.assertRaisesRegex(ValueError, "duplicate key"):
                record.read(p)


if __name__ == "__main__":
    unittest.main()
