"""Run the actual register check in the unit tier, then attack it in isolation."""

import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

with patch.object(sys, "path", [str(Path(__file__).resolve().parents[1]), *sys.path]):
    from tools import claims


class Review(unittest.TestCase):
    def test_repository(self):
        claims.verify()

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for folder in ("docs", "tools"):
            (self.root / folder).mkdir()
        self.register = self.root / claims.REGISTER
        self.coverage = self.root / claims.COVERAGE
        self.record = self.root / "record.json"
        self.record.write_text("[]")
        self.register.write_text(
            r"| CLM-001 | Compare \|x\| | Sampled | CPU | [run](../record.json) | read |"
            + "\n"
        )
        self.coverage.write_text(
            "## Review by claim\n| 001 | None | Sample | None | Change one result. |\n"
        )
        self.index = self.root / claims.INVENTORY
        digest = claims.inventory(self.root)["CLM-001"]
        self.index.write_text(f"{digest} CLM-001\n")
        self.assertEqual(claims.verify(self.root), 1)

    def test_missing_or_duplicate(self):
        for path in (self.register, self.coverage, self.index):
            original = path.read_text()
            for wrong in ("", original * 2):
                path.write_text(wrong)
                with (
                    self.subTest(file=path.name, content=wrong),
                    self.assertRaises(ValueError),
                ):
                    claims.verify(self.root)
            path.write_text(original)

    def test_wrong_layer(self):
        original = self.coverage.read_text()
        for label in (
            "Bytes | Sample | None",
            "None | Exhaustive | None",
            "None | Sample | Verified",
        ):
            self.coverage.write_text(original.replace("None | Sample | None", label))
            with self.subTest(label=label), self.assertRaises(ValueError):
                claims.inventory(self.root)

    def test_mixed_domain(self):
        for domain in ("2³²", "2^32"):
            report = f"Samples for all functions and all {domain} inputs for a subset"
            claims.check_scope("CLM-120h", report, "Measured", "None", "Mixed", "None")
        with self.assertRaises(ValueError):
            claims.check_scope(
                "CLM-120h", "All 2³² inputs", "Measured", "None", "Mixed", "None"
            )
        with self.assertRaises(ValueError):
            claims.check_scope(
                "CLM-118", "Same bytes", "Measured", "Bytes", "Sample", "Measured"
            )

    def test_unsupported_execution(self):
        original = self.register.read_text()
        for label in ("Sampled under QEMU", "Withdrawn", "Corrected"):
            self.register.write_text(original.replace("Sampled", label))
            with self.subTest(label=label), self.assertRaises(ValueError):
                claims.inventory(self.root)

    def test_stale_record(self):
        for path in (self.record, self.register, self.coverage):
            original = path.read_text()
            path.write_text(
                original.replace("CPU", "GPU")
                .replace("Change one", "Change two")
                .replace("[]", "[0]")
            )
            with (
                self.subTest(file=path.name),
                self.assertRaisesRegex(ValueError, "CLM-001"),
            ):
                claims.verify(self.root)
            path.write_text(original)
        self.record.unlink()
        with self.assertRaisesRegex(ValueError, "missing local evidence"):
            claims.inventory(self.root)

    def test_unclassified(self):
        (self.root / "docs/new-study.md").touch()
        with self.assertRaisesRegex(ValueError, "new-study"):
            claims.inventory(self.root)
