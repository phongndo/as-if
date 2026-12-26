"""Offline negative controls for the full math64 detector ledger."""

import io
import json
import subprocess
import sys
import unittest
from contextlib import redirect_stderr
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch

with patch.object(sys, "path", [str(Path(__file__).resolve().parents[1]), *sys.path]):
    from tests.oracle import math64_record as log


class Math64Record(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = json.loads(
            log.ARCHIVE.read_bytes(), object_pairs_hook=log.unique
        )

    def test_rounds(self):
        counts = log.verify(self.original)
        self.assertEqual(list(counts), list(log.ROUNDS))
        self.assertEqual(counts["defect"], {"differ": 526, "guesses": 4, "leak": 1})
        self.assertEqual(
            counts["undefined"], {"differ": 1, "leak": 3, "compiler": 1, "runtime": 59}
        )
        self.assertEqual(counts["modes"], {"watchdog": 3, "runtime": 5})
        for panel, programs in (("mpfr", 49), ("sanitized", 49), ("environments", 38)):
            self.assertEqual(len(counts[panel]), programs)

    def test_origin(self):
        for field, value in (
            ("base", "bad"),
            ("options", {}),
            ("sources", "0" * 64),
            ("finished", self.original["started"]),
            ("host", self.original["host"] | {"workers": 4.0}),
            ("host", self.original["host"] | {"mpfr": "unknown"}),
        ):
            with self.subTest(field=field), self.assertRaises(ValueError):
                log.verify(self.original | {field: value})
        with self.assertRaisesRegex(ValueError, "duplicate archive field"):
            json.loads('{"cpu":"a","cpu":"b"}', object_pairs_hook=log.unique)

    def test_reports(self):
        for kind in log.ROUNDS:
            for fault in ("command", "omit", "repeat", "summary"):
                changed = deepcopy(self.original)
                lines = changed["runs"][kind]
                if fault == "command":
                    lines[0] += " --scale 1"
                elif fault == "omit":
                    lines.pop(1)
                elif fault == "repeat":
                    lines[2] = lines[1]
                else:
                    lines[-1] += "0"
                with (
                    self.subTest(kind=kind, fault=fault),
                    self.assertRaises((ValueError, SystemExit)),
                ):
                    log.verify(changed)

    def test_attribution(self):
        for kind, old, new in (
            ("mpfr", "0 of 5262912 inputs differ", "0 of 1 inputs differ"),
            ("sanitized", "  base.h:44: abort()", "  base.h:43: abort()"),
            ("undefined", "at exit", "with last input ln_side(0)"),
            ("undefined", "764629 arrays", "764628 arrays"),
            ("undefined", " / LeakSanitizer)", " / counter only)"),
            ("undefined", "acos(3fe69ffffffffffd)", "acos(3fe69ffffffffffd, 0)"),
            ("modes", "in helper atan2_slow", "in helper atan2f"),
            ("modes", "rounding downward", "rounding to nearest"),
            ("defect", "4473 of 5262912", "4472 of 5262912"),
            ("defect", "4473 of 5262912", "0 of 5262912"),
        ):
            changed = deepcopy(self.original)
            lines = changed["runs"][kind]
            i = next(i for i, s in enumerate(lines) if old in s)
            lines[i] = lines[i].replace(old, new)
            with (
                self.subTest(kind=kind, old=old),
                self.assertRaises((ValueError, SystemExit)),
            ):
                log.verify(changed)

    def test_failed_panel_keeps_output(self):
        stream = io.StringIO()
        with redirect_stderr(stream), self.assertRaises(subprocess.CalledProcessError):
            log.output(
                sys.executable,
                "-B",
                "-c",
                "print('first defect survived');raise SystemExit(1)",
            )
        self.assertEqual(stream.getvalue(), "first defect survived\n")
