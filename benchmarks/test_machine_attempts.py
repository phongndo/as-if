"""A different mutation cannot rescue a broken proof harness."""

import contextlib
import io
import sys
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

with patch.object(sys, "path", [str(Path(__file__).resolve().parents[1]), *sys.path]):
    from tests.machine import bytes as image
    from tests.machine import ptx


class Attempts(unittest.TestCase):
    @staticmethod
    def image_attempt(*failures):
        alternate = image.Case("code", "text", 2, True)
        first = alternate._replace(offset=1, more=(alternate,) * len(failures))
        args = SimpleNamespace(log=io.StringIO(), jobs=1, timeout=20)
        library = SimpleNamespace(functions={"fn": ()}, stops=set())
        output = io.StringIO()
        with (
            patch.object(image, "Image", return_value=library),
            patch.object(image, "theorem", return_value=("M", "thm", [])),
            patch.object(image, "cases", return_value=([first], [])),
            patch.object(image, "order"),
            patch.object(image, "keep", return_value=[]),
            patch.object(image, "run", side_effect=[*failures, (True, "read")]) as run,
            patch.object(image, "judge", return_value=("found", "read")),
            contextlib.redirect_stdout(output),
        ):
            words = image.test("x86", "fn", args)
            status = image.summary(words)
        return run.call_count, words, status, output.getvalue()

    def test_image_failure_is_terminal(self):
        for msg in ("took more than 20 s", "missing file", "did not see new byte"):
            with self.subTest(msg):
                calls, words, status, _ = self.image_attempt(image.Unknown(msg))
                self.assertEqual((calls, words, status), (1, ["UNKNOWN"], 2))

    def test_image_keeps_limits_and_refusals_separate(self):
        calls, words, status, output = self.image_attempt(
            image.Limit(), image.Refused()
        )
        self.assertEqual(calls, 3)
        self.assertEqual(words, ["LIMIT before", "refused before", "found"])
        self.assertEqual(status, 0)
        self.assertIn("1 cases end as they must: 1 found", output)
        self.assertIn("after a limit: 1, after refusal: 1", output)

    def test_image_failure_after_limit(self):
        calls, words, status, _ = self.image_attempt(image.Limit(), image.Unknown())
        self.assertEqual((calls, words, status), (2, ["LIMIT before", "UNKNOWN"], 2))

    def test_ptx_replacement(self):
        change = ptx.Change("constant", 42, b"3", b"2")
        case = ptx.Case("changed", "fn", change, True, (change,))
        for fault, expected, status in (
            (ptx.Unknown("timeout"), ["UNKNOWN"], 2),
            (ptx.Unknown("did not see"), ["UNKNOWN"], 2),
            (ptx.Limit(), ["LIMIT before", "found"], 0),
            (ptx.Refused(), ["refused before", "found"], 0),
        ):
            with (
                self.subTest(fault),
                patch.object(ptx, "run", side_effect=[fault, ([], "read")]) as run,
            ):
                words = ptx.words_of(ptx.attempt(None, None, case, 20))
                self.assertEqual(run.call_count, len(expected))
                self.assertEqual(words, expected)
                self.assertEqual(ptx.summary(words)[1], status)
