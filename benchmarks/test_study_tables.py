"""Keep losses and inconclusive comparisons visible in the checked pages."""

import unittest
from types import SimpleNamespace

import study_tables as tables
from row_report import CASES, MASKED, ROW
from scipy_ndimage import plan


class Tables(unittest.TestCase):
    def setUp(self):
        self.row = ["short15", "0.670–0.677 L"]
        self.expected = tables.table(["Call", "Ratio"], [self.row])

    def test_surrounded_by_text(self):
        tables.check(f"title\n\n{self.expected}\n\nlimits\n", self.expected)

    def test_edited_or_unreported(self):
        s = self.expected
        for text in [
            s.replace("0.677", "0.667"),
            s.replace(" L ", " A "),
            s.replace("short15", "chart"),
            s.rsplit("\n", 1)[0],
            s + "\n| spots | 1.000 I |",
            "| other | 1.000 I |\n" + s,
            s + "\n\n" + s,
            "no table",
        ]:
            with self.subTest(text=text), self.assertRaises(ValueError):
                tables.check(text, s)

    def test_missing_column(self):
        with self.assertRaisesRegex(ValueError, "incomplete"):
            tables.table(["Call", "Clang", "GCC"], [self.row])

    def test_inconclusive_stock_result_blocks_the_claim(self):
        case = plan.FULL[0]
        rows = [
            SimpleNamespace(
                case=case,
                baseline=base,
                candidate=candidate,
                decision="inconclusive" if base == "gcc" else "advantage",
            )
            for base, candidate in plan.STANDARD
        ]
        with self.assertRaisesRegex(ValueError, f"portfolio result on {case}"):
            tables.filters(rows)

    def test_raw_words_must_beat_every_comparator(self):
        rows = [
            SimpleNamespace(
                case=case,
                baseline=ROW,
                candidate=MASKED,
                decision="loss",
            )
            for case in CASES
        ]
        with self.assertRaisesRegex(ValueError, "BF16 portfolio result"):
            tables.bf16(rows)
