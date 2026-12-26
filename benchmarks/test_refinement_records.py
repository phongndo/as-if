"""Damage real Alive2 records and replay the same commands as the evidence tier."""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

LLVM = Path(__file__).resolve().parents[1] / "tests" / "llvm"
DATA = LLVM / "evidence"


class RefinementRecords(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.changed = Path(tmp.name) / "record.jsonl"

    def run_reader(self, name, *paths, error=None):
        result = subprocess.run(
            [sys.executable, "-BO", LLVM / f"{name}.py", "--read", *paths],
            text=True,
            capture_output=True,
            check=False,
        )
        if error is None:
            self.assertEqual(result.returncode, 0, result.stderr)
        else:
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(error, result.stderr)
        return result.stdout

    def test_solver_disagreement_inside_one_record(self):
        z3 = [DATA / "refine.jsonl", DATA / "refine-shapes.jsonl"]
        path = DATA / "refine-bitwuzla.jsonl"
        lines = path.read_text().splitlines()
        original = self.run_reader("refine", *z3, path)
        self.assertIn("root scalar half: 42 correct", original)
        index = next(
            i
            for i, line in enumerate(lines)
            if json.loads(line)["query"] == "root half oeq 2 scalar"
        )
        row = json.loads(lines[index])
        for update, error in (
            (
                {"obligations": {"pre": "sat", "value": "sat"}},
                "obligations give incorrect",
            ),
            ({"obligations": {"pre": "unsat"}}, "obligations give unknown: vacuous"),
            ({"obligations": {"value": "timeout"}}, "obligations give timeout"),
            ({"obligations": {"value": "pass"}}, "invalid solver response"),
            ({"obligations": {"bogus": "sat"}}, "invalid obligation name"),
            ({"seconds": -1}, "invalid time"),
            ({"seconds": True}, "invalid time"),
            ({"seconds": float("nan")}, "invalid time"),
            ({"verdict": "pass"}, "unknown verdict"),
        ):
            with self.subTest(update=update):
                lines[index] = json.dumps(row | update)
                self.changed.write_text("\n".join(lines))
                self.run_reader("refine", *z3, self.changed, error=error)
        del row["obligations"]
        lines[index] = json.dumps(row)
        self.changed.write_text("\n".join(lines))
        self.run_reader("refine", *z3, self.changed, error="inconsistent refinement")

    def test_reject_ambiguous_json(self):
        for field in ("verdict", "value"):
            with self.subTest(field=field):
                self.changed.write_text(
                    '{"obligations":{"value":"sat","value":"unsat"}}'
                    if field == "value"
                    else '{"verdict":"timeout","verdict":"correct"}'
                )
                self.run_reader(
                    "refine", self.changed, error=f"duplicate field '{field}'"
                )
        self.changed.write_text("")
        self.run_reader("refine", self.changed, error="no refinement queries")

    def test_loop_outcomes(self):
        for stem in ("exact", "lin-rec", "row-nest"):
            path = DATA / f"{stem}-refine.jsonl"
            driver = stem.replace("-", "_") + "_refine"
            self.run_reader(driver, path)
            lines = path.read_text().splitlines()
            index = next(
                i for i, line in enumerate(lines) if json.loads(line)["why"] == "time"
            )
            row = json.loads(lines[index])
            for update in (
                {"answer": "proved"},
                {"answer": "missing"},
                {"why": ""},
                {"why": "skipped"},
            ):
                with self.subTest(driver=driver, update=update):
                    lines[index] = json.dumps(row | update)
                    self.changed.write_text("\n".join(lines))
                    self.run_reader(driver, self.changed, error="inconsistent answer")
