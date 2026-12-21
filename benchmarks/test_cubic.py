"""Fault injection for the T4 archive, also used on hosts without CUDA."""

import contextlib
import io
import unittest
from unittest.mock import patch

import cubic


class Pilot(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lines = (cubic.DIR / "t4.txt").read_text().splitlines()
        cls.files = cubic.transfer.pieces(cubic.DIR, cls.lines, "cubic")

    def test_source_change(self):
        self.assertTrue(cubic.source_match(self.lines))
        with patch.object(cubic.bundle, "CUBIC", cubic.bundle.CUBIC[1:]):
            self.assertFalse(cubic.source_match(self.lines))
            with self.assertRaisesRegex(ValueError, "source drift"):
                cubic.check(current=True)
            with self.assertRaisesRegex(ValueError, "source drift"):
                cubic.check(capture=True)
        with (
            patch.object(cubic, "LOG_SHA", "0" * 64),
            self.assertRaisesRegex(ValueError, "unexpected transcript"),
        ):
            cubic.check()

    def test_eviction(self):
        for bad in (
            self.lines[:-1],
            self.lines + self.lines[-1:],
            ["failed sparse"] + self.lines,
            [s for s in self.lines if not s.startswith("piece asif-scores.")],
            [s for s in self.lines if not s.startswith("file cubic-code ")],
            [s.replace("asif-scores.00", "asif-scores.01") for s in self.lines],
            [
                s.replace("asif-scores.00 211624", "asif-scores.00 211623")
                for s in self.lines
            ],
        ):
            with self.assertRaises(ValueError):
                cubic.transfer.pieces(cubic.DIR, bad, "cubic")

    def test_no_skips(self):
        cubic.census(self.lines)
        cubic.forced(self.lines)
        for key in (
            "progress 95 ",
            "census guards ",
            "census mutation ",
            "census root ",
            "checked task=map",
        ):
            with self.assertRaises(ValueError):
                cubic.census([s for s in self.lines if not s.startswith(key)])
        with self.assertRaises(ValueError):
            cubic.forced([s.replace("3f366d09", "3f366d08") for s in self.lines])
        with self.assertRaises(ValueError):
            cubic.census(
                [
                    s.replace("census mutation 230", "census mutation 0")
                    for s in self.lines
                ]
            )

    def test_hidden_row(self):
        # The final row cannot affect the unique maximum. All words count.
        data = self.files["scores"]
        with contextlib.redirect_stdout(io.StringIO()):
            with self.assertRaisesRegex(ValueError, "2/16/15"):
                cubic.scores(data[:-4] + b"\x01\0\0\0", self.lines)
            with self.assertRaisesRegex(ValueError, "length"):
                cubic.scores(data[:-4], self.lines)

    def test_code(self):
        data = self.files["cubic-code"]
        cubic.code(data, self.lines)
        with self.assertRaisesRegex(ValueError, "archive"):
            cubic.code(data.replace(b"FFMA.RP", b"FFMA.RN", 1), self.lines)

    def test_speed(self):
        lines = self.files["cubic-times"].splitlines()
        self.assertEqual(len(cubic.read_times(self.files["cubic-times"])), 18)
        for bad in (
            lines[:-1],
            lines + [lines[-1]],
            lines[:1] + lines[2:],
            [*lines[:3], lines[2], *lines[4:]],
            [*lines[:1], lines[1].replace(b"67108864", b"1"), *lines[2:]],
            [*lines[:-1], lines[-1].rsplit(b",", 1)[0] + b",nan"],
        ):
            with self.assertRaises(ValueError):
                cubic.read_times(b"\n".join(bad))
