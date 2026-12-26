"""Damage parsed fields, so the record hash cannot mask a weak reader."""

import copy
import gzip
import json
import unittest
from unittest.mock import patch

import scalar_record as record
import scalar_words as runner


class ScalarRecords(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.clean = json.loads(gzip.decompress(record.RECORD.read_bytes()))
        cls.expected = record.reference()
        record.verify(cls.clean, cls.expected)

    def rejects(self, field, value, why):
        with self.subTest(field=field, reason=why):
            damaged = {**self.clean, field: value}
            with self.assertRaisesRegex(ValueError, why):
                record.verify(damaged, self.expected)

    def test_provenance(self):
        self.rejects("schema", 2.0, "comparison schema")
        self.rejects("revision", self.clean["revision"][:8], "invalid revision")
        self.rejects("start", self.clean["sweep"], "sweep order")
        self.rejects("sweep", self.clean["end"], "sweep order")
        self.rejects("features", self.clean["features"][1:], "host identity")
        path = "kernels/x86_64/math_core_cr.h"
        self.assertIn(path, self.clean["sources"])
        self.rejects(
            "sources", {**self.clean["sources"], path: "0" * 64}, "stale source"
        )
        with (
            patch.object(runner.subprocess, "check_output", return_value=b"stale"),
            self.assertRaisesRegex(ValueError, "uncommitted measurement input"),
        ):
            runner.check_revision(
                self.clean["revision"], {path: self.clean["sources"][path]}
            )

    def test_build(self):
        self.rejects("cc1", [*self.clean["cc1"], "-fwrapv"], "instrumentation flags")
        self.rejects("ubsan", "", "instrumentation flags")
        build = copy.deepcopy(self.clean["build"])
        build[1].remove("-fno-sanitize-recover=all")
        self.rejects("build", build, "instrumentation flags")
        self.rejects("image", "a" * 64, "image identity")
        self.rejects("runtime", {}, "instrumented files")
        binaries = self.clean["binaries"].copy()
        binaries["candidate.o"] = binaries["checked.o"]
        self.rejects("binaries", binaries, "binary digests")
        binaries["candidate.o"] = "0" * 64
        self.rejects("binaries", binaries, "candidate identity")
        for name in record.CHECKED:
            bad = self.clean["binaries"] | {name: "a" * 64}
            self.rejects("binaries", bad, "instrumented comparison identity")
        layout = self.clean["layout"].split()
        self.assertEqual(len(layout), 4 + 2 * 101)
        # Shift the last function address or invert a fixed-NaN rule.
        for i in (-2, -1):
            other = layout.copy()
            other[i] = str(int(other[i]) ^ 1)
            self.rejects("layout", " ".join(other) + "\n", "image layout")

    def test_controls(self):
        controls = self.clean["control"]
        self.assertEqual(len(controls), 19)
        for i in range(len(controls)):
            self.rejects(
                "control", controls[:i] + controls[i + 1 :], "incorrect control"
            )
        damaged = copy.deepcopy(controls)
        damaged[-1][1] = True  # True compares equal to 1.
        self.rejects("control", damaged, "incorrect control")
        damaged[-1][1] = 1
        damaged[-1][2] = damaged[0][2]
        self.rejects("control", damaged, "incorrect control")

    def test_rows(self):
        self.rejects("jobs", True, "worker count")
        self.rejects("jobs", 0, "worker count")
        self.rejects(
            "sweep_command",
            [*self.clean["sweep_command"][:-1], "sample"],
            "sweep command",
        )
        self.rejects("sample", "0" * 64, "sample identity")
        rows = self.clean["results"]
        self.rejects("results", rows[:-1], "wrong result count")
        self.rejects("results", [*rows, rows[-1]], "wrong result count")
        for i, j in ((0, 2), (72, 65), (100, -1), (101, 1), (102, -1)):
            fields = rows[i].split()
            fields[j] = "0" if fields[j] != "0" else "1"
            self.rejects(
                "results",
                [*rows[:i], " ".join(fields), *rows[i + 1 :]],
                f"wrong three-way result in row {i}$",
            )
        # Equal and opposite changes preserve a sum over all intervals.
        fields = rows[0].split()
        fields[2] = f"{int(fields[2], 16) + 1:016x}"
        fields[3] = f"{int(fields[3], 16) - 1:016x}"
        self.rejects(
            "results", [" ".join(fields), *rows[1:]], "wrong three-way result in row 0$"
        )

    def test_tables(self):
        def array(shape):
            return {
                "castKind": "ArrayToPointerDecay",
                "inner": [
                    {
                        "kind": "DeclRefExpr",
                        "type": {"qualType": "const uint32_t" + shape},
                    }
                ],
            }

        def bound(n):
            return {"kind": "IntegerLiteral", "value": str(n)}

        regular = "asif_bessel_eval_df_poly"
        modified = "asif_ibessel_eval_df"
        dawson = "asif_dawsn_eval_df_poly"
        arrays = [array("[10]"), array("[10]")]
        runner.table_size(regular, [*arrays, bound(10), {}])
        runner.table_size(modified, [*arrays, bound(9), {}])
        runner.table_size(dawson, [array("[10][2]"), bound(9), {}])
        for name, args, why in (
            (dawson, [array("[9][2]"), bound(8), {}], "polynomial too short"),
            (dawson, [array("[10]"), bound(9), {}], "expected"),
            (modified, [*arrays, bound(10), {}], "expected"),
            (regular, [arrays[0], array("[9]"), bound(10), {}], "expected"),
            (regular, [arrays[0], bound(10), {}], "polynomial table count"),
            (regular, [*arrays, {"kind": "DeclRefExpr"}, {}], "nonliteral"),
        ):
            with self.assertRaisesRegex(ValueError, why):
                runner.table_size(name, args)
        self.rejects(
            "tables", {**self.clean["tables"], regular: 25.0}, "polynomial tables"
        )
