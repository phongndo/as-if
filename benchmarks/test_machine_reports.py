"""Exercise the hosted machine checks with synthetic Lean and Make output."""

import argparse
import contextlib
import io
import os
import re
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import MagicMock, call, patch

ROOT = Path(__file__).resolve().parents[1]
with patch.object(sys, "path", [str(ROOT), str(ROOT / "tests/machine"), *sys.path]):
    from tests.isa import arm_micro as arm
    from tests.machine import bits, defects, ptx, stops
    from tests.machine import bytes as image
    from tools import ci, machine_reports


def validate(target, reports):
    trace = f"kernels/targets.mk:1: target '{target}' does not exist"
    with contextlib.redirect_stdout(io.StringIO()):
        ci.validate([trace, *reports], {target}, set())


class Reports(unittest.TestCase):
    def test_missing_duplicate_and_conflicting_outcomes(self):
        # The PTX forms run once for Lean and once inside the archive reader.
        generated = "384 tests, 136 instructions, 349551 rows"
        self.assertEqual(machine_reports.BY_TARGET["ptx64-lean"].count(generated), 2)
        conflicts = {
            "x86-micro": "137 planted defects, 1 missed",
            "arm-micro": "MISSED vector-deleted: no check",
            "machine-stops": "without an imported function: NOT found by none",
            "machine-ptx": "PTX asif_m64_copy: same passes, changed WRONG, other passes",
            "ptx64-lean": "expected.bin was not compared",
            "tpu-text-proof": "math32.mlir: 0 functions and the head, 0 bytes",
            "machine-bytes-ci": "0 cases end as they must: 0 found",
            "machine-bytes": "86 cases end as they must: 26 found, 1 unknown",
            "machine-bytes32": "x86 as_if_eluf_cr 0x1205b 7901 reverse: proved",
            "quant-defects": "19 changes found, 6 controls pass",
            "machine-defects": "84 defects: 76 found, 1 unexpected",
        }
        self.assertEqual(conflicts.keys(), machine_reports.BY_TARGET.keys())
        for target, conflict in conflicts.items():
            reports = machine_reports.BY_TARGET[target]
            self.assertTrue(reports)
            self.assertEqual(ci.BY_TARGET[target], reports)
            validate(target, reports)
            with self.subTest(target=target), self.assertRaises(ValueError):
                validate(target, [*reports, conflict])
            for i, report in enumerate(reports):
                with self.subTest(target=target, line=report):
                    with self.assertRaises(ValueError):
                        validate(target, reports[:i] + reports[i + 1 :])
                    with self.assertRaises(ValueError):
                        validate(target, [*reports, report])

    def test_micro_plans(self):
        # Read the actual declarations. A forgotten end of either table
        # must fail even if the driver and its aggregate counts agree.
        x86 = (ROOT / "tests/isa/X86Micro.lean").read_text()
        new, base = x86.split("def newDefects :", 1)[1].split("def defects :", 1)
        names = re.findall(r'\("([^"]+)",', base.split("] ++ newDefects", 1)[0] + new)
        self.assertEqual(len(set(names)), 137)
        self.assertEqual(
            names,
            [
                m[1]
                for row in machine_reports.BY_TARGET["x86-micro"]
                if (m := re.match(r"defect (.*): [0-9]+ records have it", row))
            ],
        )
        self.assertEqual(
            arm.trials(),
            [
                row[3:].split(":")[0]
                for row in machine_reports.BY_TARGET["arm-micro"]
                if row.startswith("ok ") and not row.startswith("ok archive")
            ],
        )

    def test_intermediate_diagnostics(self):
        for target, lines in {
            "machine-ptx": [
                "a change of a statement that does nothing: WRONG: proved",
                "the last line for these two: 1 cases end as they must: 1 found",
                "no end, then a changed constant: refused: the executor stops",
            ],
            "machine-bytes": [
                "code: LIMIT: out of fuel",
                "no rule: refused: no instruction",
            ],
            "machine-defects": ["made-up-limit: limit: Sound/Value:foldTr_sound"],
            "quant-defects": ["x86 Nearest: LIMIT: 0x107c, and: or"],
            "ptx64-lean": [
                "lean-build: LEAN_NUM_THREADS=2",
                "Build completed successfully.",
            ],
            "tpu-text-proof": [
                "math64.mlir: planted another name in a statement: f says g"
            ],
        }.items():
            validate(target, [*lines, *machine_reports.BY_TARGET[target]])
        self.assertFalse(machine_reports.unexpected("other", "without a change"))

    def test_unmatched_machine_lines(self):
        for target, line in (
            ("machine-stops", "BAD branch: wrong place"),
            ("machine-ptx", "changed: UNKNOWN: no theorem"),
            ("ptx64-lean", "the reader refuses 0 of 10 wrong texts"),
            ("ptx64-lean", "384 tests, 0 rows: no wrong word on Tesla T4 (sm_75)"),
            ("machine-bytes", "arm64 unexpected_function"),
            ("machine-bytes-ci", "same: WRONG: no proof"),
            ("machine-bytes32", "planned: x86 as_if_eluf_cr 0x1205b 7801 same"),
            ("quant-defects", "x86 Nearest: UNKNOWN: no instruction"),
        ):
            with self.subTest(line=line), self.assertRaises(ValueError):
                validate(target, [*machine_reports.BY_TARGET[target], line])


class ArmReplay(unittest.TestCase):
    ROW = "T edf74 1007724e e587dd21 6000000 9 > edf78 9 14=2000000fcdbc"
    FAULT = "T a2720 184f7bdc e9543d23 0 a > fault"
    VECTORS = f"{ROW}\n{FAULT}\n"
    INPUTS = arm.inventory(VECTORS)
    TOTAL = "2 vectors, 2 different words, 1 faults\n"
    ZERO = "0 different: 0 another result, 0 stops, 0 refused\n"
    ONE = "1 different: 1 another result, 0 stops, 0 refused\n"
    RESULT = f"DIFFERENT {ROW}\n  model [14=2000000fcdbd]\n"

    def test_selection_and_budget(self):
        for names in ([], ["none", "none"], ["none", "unknown"], [""]):
            with self.assertRaises(ValueError):
                arm.trials(names)
        for rules in (arm.RULES[:-1], [*arm.RULES[:-1], arm.RULES[0]]):
            with patch.object(arm, "RULES", rules), self.assertRaises(ValueError):
                arm.trials()
        with tempfile.TemporaryDirectory() as tmp:
            data = Path(tmp) / "sample"
            data.write_text(self.VECTORS)
            futures = arm.concurrent.futures
            for budget, request, workers in (("1", 4, 1), ("3", 2, 2)):
                with (
                    patch.dict(os.environ, LEAN_NUM_THREADS=budget),
                    patch.object(
                        futures, "ThreadPoolExecutor", wraps=futures.ThreadPoolExecutor
                    ) as pool,
                    patch.object(arm, "rule", return_value=""),
                    patch.object(arm.subprocess, "run") as run,
                    contextlib.redirect_stdout(io.StringIO()),
                ):
                    run.return_value = SimpleNamespace(
                        returncode=0, stdout=self.TOTAL + self.ZERO, stderr=""
                    )
                    self.assertEqual(arm.plant(data, ["none"], request), 0)
                    pool.assert_called_once_with(workers)
                    self.assertEqual(
                        run.call_args.kwargs["env"]["LEAN_NUM_THREADS"], "1"
                    )
                    self.assertEqual(os.environ["LEAN_NUM_THREADS"], budget)

    def test_transcript(self):
        def check(name, body, code=1, err=""):
            run = SimpleNamespace(stdout=body, stderr=err, returncode=code)
            return arm.outcome(name, self.INPUTS, run)

        clean = self.TOTAL + self.ZERO
        count = "2 tests, and not the number in the file\n"
        changed = self.RESULT + self.TOTAL + self.ONE
        self.assertEqual(check("vector-deleted", clean + count), [0, 0, 0])
        self.assertEqual(check("vector-result", changed), [1, 0, 0])
        self.assertEqual(check("all-other", changed), [1, 0, 0])
        for case in (
            ("none", clean, 1),
            ("none", clean + clean, 0),
            ("vector-deleted", clean),
            ("vector-deleted", clean + "1 tests, and not the number in the file\n"),
            ("vector-deleted", changed + count),
            ("vector-word", changed, 0),
            ("vector-word", changed, 1, "error"),
            ("all-stop", changed),
            ("adc-carry", clean),
            ("adc-carry", changed.replace("1 different:", "0 different:")),
            ("adc-carry", changed.replace("2 different words", "1 different words")),
            ("adc-carry", self.RESULT + self.TOTAL),
            ("adc-carry", self.TOTAL + self.ONE),
            ("adc-carry", self.RESULT + changed),
            ("adc-carry", changed + self.ONE),
            ("adc-carry", changed.replace(self.ROW, self.FAULT)),
            ("adc-carry", changed.replace("1 another result", "3 another result")),
        ):
            with self.subTest(case=case), self.assertRaises(ValueError):
                check(*case)


ALLOWED = "'Test.fn' depends on axioms: [propext, Classical.choice, Quot.sound]"
CLOSED = "'Test.fn' does not depend on any axioms"


class MachineOracle(unittest.TestCase):
    def test_worker_budget(self):
        def jobs(budget, requested=None):
            env = {} if budget is None else {"LEAN_NUM_THREADS": budget}
            argv = (
                ["driver"]
                if requested is None
                else ["driver", "--jobs", str(requested)]
            )
            with (
                patch.dict(os.environ, env, clear=True),
                patch.object(sys, "argv", argv),
            ):
                return image.parse_worker_args(argparse.ArgumentParser()).jobs

        self.assertEqual(jobs(None), 2)
        self.assertEqual(jobs(None, 4), 4)
        self.assertEqual(jobs("1"), 1)
        self.assertEqual(jobs("3"), 2)
        self.assertEqual(jobs("3", 1), 1)
        self.assertEqual(jobs("3", 5), 3)
        for budget, requested in (("0", 1), ("x", 2), ("", 1), ("2", 0), (None, -1)):
            with (
                self.subTest(budget=budget, requested=requested),
                contextlib.redirect_stderr(io.StringIO()),
                self.assertRaises(SystemExit) as error,
            ):
                jobs(budget, requested)
            self.assertEqual(error.exception.code, 2)

    def test_worker_environment(self):
        parent = {"LEAN_NUM_THREADS": "3", "LEAN_PATH": "parent"}
        ok = SimpleNamespace(returncode=0, stdout="", stderr="")
        changed = SimpleNamespace(returncode=0, stdout="changes 8\n")
        with (
            patch.dict(os.environ, parent),
            tempfile.TemporaryDirectory() as folder,
            patch.object(defects, "needed", return_value=[]),
            patch.object(defects, "CORE", ["Basic"]),
            patch("subprocess.run", side_effect=[ok, ok, changed]) as run,
        ):
            image.Build(folder, [], 1).lean("Test", "")
            self.assertEqual(defects.run(None), (None, "accepted"))
            self.assertEqual(bits.part("LO HI", 0, 1, 1), set())
            compile_image, compile_core, check_bits = run.call_args_list
            for launch in run.call_args_list:
                self.assertEqual(launch.kwargs["env"]["LEAN_NUM_THREADS"], "1")
            for launch in (compile_image, compile_core):
                (argv,) = launch.args
                output = Path(argv[argv.index("-o") + 1])
                library = Path(launch.kwargs["env"]["LEAN_PATH"])
                self.assertTrue(
                    library.is_absolute() and output.is_relative_to(library)
                )
            self.assertEqual(check_bits.kwargs["env"]["LEAN_PATH"], "parent")
            self.assertEqual({k: os.environ[k] for k in parent}, parent)

    def test_ptx_controls_are_separate(self):
        library = SimpleNamespace(
            files={}, modules=[], functions=dict.fromkeys(ptx.FIRST, b"\tret;\n")
        )
        theorem = ptx.Theorem("M", ["Test.fn"], [], {}, set())
        edit = ptx.Change("constant", 0, b"3", b"4")
        cases = [
            ptx.Case("same"),
            ptx.Case("changed", "fn", edit, True),
            ptx.Case("other", "other", edit),
        ]

        def attempt(library, found, case, timeout, defect=None):
            if defect == "stale":
                return [("UNKNOWN", "did not see new text")]
            if defect == "limit":
                return [("LIMIT", "limit"), ("found", "proof failed")]
            if case.name == "dead":
                return [("WRONG", "proved")]
            if not case.name:
                return [("refused", "no target"), ("found", "proof failed")]
            return [("found" if case.fails else "passes", "inspected")]

        output = io.StringIO()
        with (
            patch.object(sys, "argv", ["ptx.py"]),
            patch.dict(os.environ, {"LEAN_NUM_THREADS": "1"}),
            patch.object(
                ptx, "ThreadPoolExecutor", wraps=ptx.ThreadPoolExecutor
            ) as workers,
            patch.object(ptx.tool, "MODULES", []),
            patch.object(ptx, "Library", return_value=library),
            patch.object(ptx, "candidates", return_value={}),
            patch.object(ptx, "prepare"),
            patch.object(ptx, "theorem", return_value=theorem),
            patch.object(ptx, "cases", return_value=(cases, [], [])),
            patch.object(ptx, "changes", return_value=[edit]),
            patch.object(ptx, "run", return_value=(theorem.names, "proved")),
            patch.object(ptx, "attempt", side_effect=attempt),
            contextlib.redirect_stdout(output),
        ):
            self.assertEqual(ptx.main(), 0)
        self.assertEqual(workers.call_args_list, [call(1)] * len(ptx.FIRST))
        validate("machine-ptx", output.getvalue().splitlines())

    def test_positive_proof_inspection(self):
        memory = SimpleNamespace(offset={"text": 7}, byte=lambda chunk, at: 43)
        case = image.Case("same")

        def inspect(messages):
            return image.verdict(memory, "M", "Test.fn", case, "", [], messages, [], [])

        info = ["byte 43", "looked at 2"]
        for evidence in (ALLOWED, CLOSED):
            self.assertEqual(inspect([*info, evidence]), (False, "proved"))
        for records in (
            info,
            [*info, ALLOWED, CLOSED],
            [*info, "'Test.fn' depends on axioms: "],
            [*info, "'Test.fn' depends on axioms: [sorryAx]"],
            [*info, "'Test.other' depends on axioms: [propext]"],
            [*info, "lost sorryAx", ALLOWED],
            [*info, "byte 42", ALLOWED],
            ["byte 42", "looked at 2", ALLOWED],
            ["byte 43", "looked at 0", ALLOWED],
        ):
            with self.subTest(records=records), self.assertRaises(image.Unknown):
                inspect(records)

    def test_ptx_theorem_identity(self):
        library = SimpleNamespace(tables={}, files={})
        theorem = ptx.Theorem("M", ["Test.fn"], [], {}, set())
        info = ["read true true", "looked at Test.fn"]
        with (
            patch.object(ptx, "order", return_value=["M"]),
            patch.object(ptx, "imports", return_value=[]),
            patch.object(ptx, "read", return_value="import L\n"),
            patch.object(ptx, "look", return_value="true"),
            patch.object(ptx.tempfile, "TemporaryDirectory"),
            patch.object(ptx, "Build") as build,
        ):

            def inspect(messages):
                build.return_value.lean.return_value = [], messages
                return ptx.run(library, theorem, "fn", None, 1)

            self.assertEqual(inspect([*info, ALLOWED]), (["Test.fn"], "proved"))
            for records in (
                info,
                [*info, ALLOWED, ALLOWED],
                [*info, ALLOWED, "read false true"],
                [*info, ALLOWED, "looked at Test.other"],
            ):
                with self.subTest(records=records), self.assertRaises(ptx.Unknown):
                    inspect(records)

    def test_stop_labels(self):
        names = sorted(stops.CASES)
        with patch.object(stops, "lean") as lean:

            def inspect(labels):
                lean.return_value = 0, "\n".join(f'good {name}: ""' for name in labels)
                return stops.run(MagicMock(), None)[0]

            self.assertEqual(inspect(names), set())
            for labels in (names[:-1], [*names[:-1], "ptx"], [*names[:-1], "other"]):
                with self.assertRaises(SystemExit):
                    inspect(labels)

    def test_planted_stops(self):
        bad = [
            {"ptx", "behind", "choice"},
            {"settle"},
            {"loose"},
            {"import"},
            {"observed"},
        ]

        def drive(cases):
            output = io.StringIO()
            with (
                patch.object(sys, "argv", ["stops.py"]),
                patch.object(stops.tempfile, "TemporaryDirectory"),
                patch.object(stops, "planted"),
                patch.object(
                    stops, "run", side_effect=[(s, "") for s in [set(), *cases]]
                ),
                contextlib.redirect_stdout(output),
            ):
                return stops.main(), output.getvalue().splitlines()

        status, records = drive(bad)
        self.assertEqual(status, 0)
        validate("machine-stops", records)
        self.assertEqual(drive([*bad[:-1], set()])[0], 1)
        self.assertEqual(drive([*bad[:-1], {"observed", "settle"}])[0], 1)
