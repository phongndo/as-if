#!/usr/bin/env python3
"""Reject incomplete discovery runs and unsupported claims of proof.

Running this file as a script includes the actual C and polynomial screens.
Unit-test discovery exercises the readers, controls and rational cuts alone.
"""

from __future__ import annotations

import contextlib
import io
import json
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent
with patch.object(sys, "path", [str(ROOT), *sys.path]):
    from tools import discover

GATES = """GATE 0.5 0x3f2b1c00 100001 0 0x3f3d244b 100001 0
GATE 1.0 0x3f927d5d 100001 0 0x3fa3a4ba 100001 0
GATE 2.0 0x4002b05e 100001 0 0x400def0c 100001 0"""
ROOTS = """CAND 1_div_sqrtf 131084 1 1 1 3f800001:3f800000:3f7fffff:1
CAND lomont_nr2 131084 0 0 0
CAND asif_pure_f32_cr_rsqrtf 131084 0 0 0"""


def atan_bound(n: int, terms: int):
    return sum(
        Fraction((-1) ** i, (2 * i + 1) * n ** (2 * i + 1)) for i in range(terms)
    )


def side(word: int, c: Fraction, gelu: bool) -> bool:
    """Sign of f(x)-c on the two sides of a proposed cut, using rationals.

    For 0 < x < 3 the exponential series terms decrease from the
    fourth term on, also after integrating exp(-t²/2) from 0 to x.
    Even and odd truncations past that point bracket the result.
    """
    x = Fraction.from_float(discover.u2f(word))
    if not 0 < x < 3:
        raise ValueError("outside series check")
    term = x if gelu else Fraction(1)
    a = term
    for i in range(1, 42):
        term *= (-x * x / (2 * i)) if gelu else (-x / i)
        b = a + (term / (2 * i + 1) if gelu else term)
        if i == 41:
            # b is the lower bound, a the upper.
            if gelu:
                # GELU(x) = x/2 + x * integral / sqrt(2 pi).
                # Bound pi by Machin's identity and alternating arctangents.
                lo = 16 * atan_bound(5, 10) - 4 * atan_bound(239, 11)
                hi = 16 * atan_bound(5, 11) - 4 * atan_bound(239, 10)
                if b <= 0 or c <= x / 2:
                    raise ValueError("unexpected sign at GELU cut")
                lower = (x * b) ** 2 - (c - x / 2) ** 2 * 2 * hi
                upper = (x * a) ** 2 - (c - x / 2) ** 2 * 2 * lo
            else:
                lower, upper = x - c - c * a, x - c - c * b
            if not lower <= upper or lower <= 0 <= upper:
                raise ValueError("cut unresolved")
            return lower > 0
        a = b
    raise ValueError("no series bound")


def check_gate(row):
    name, threshold = row["name"].split("_c=")
    if (
        name not in ("gelu", "silu")
        or row["tier1_tested"] != 100001
        or row["tier1_diffs"] != 0
    ):
        raise ValueError(row)
    c = Fraction(threshold)
    w = int(row["params"][f"{name}_cut"], 16)
    if side(w - 1, c, name == "gelu") or not side(w, c, name == "gelu"):
        raise ValueError("incorrect threshold")


def validate(data):
    gates = [r.name for r in discover.parse_gates(GATES)]
    roots = [r.name for r in discover.parse_rsqrt(ROOTS, 131084)]
    polys = ["cegis_exp2_poly_fma", "cegis_log2_poly_fma"]
    if [row["name"] for row in data] != roots + polys + gates:
        raise ValueError("unexpected candidate list")
    for row in data:
        if row["tier3_status"] != "unverified" or row["tier3_lean_module"] is not None:
            raise ValueError("unjustified proof")
        if row["name"] in gates:
            check_gate(row)
        elif row["name"] in polys:
            if row["tier1_tested"] != 4097 or not 0 <= row["max_ulp"] <= 1:
                raise ValueError(row)
        elif row["tier1_tested"] != 131084 or (row["tier1_diffs"] == 0) != (
            row["name"] == roots[-1]
        ):
            raise ValueError(row)


class Discovery(unittest.TestCase):
    def test_gate_oracle(self):
        for row in discover.parse_gates(GATES):
            check_gate(vars(row))
            if row.params is None:
                self.fail("missing cut")
            key = next(iter(row.params))
            word = int(row.params[key], 16)
            for delta in (-1, 1):
                with self.assertRaises(ValueError):
                    check_gate(vars(row) | {"params": {key: hex(word + delta)}})

    def test_gate_silu(self):
        rows = discover.parse_gates(GATES.replace("244b 100001 0", "244b 100001 91"))
        self.assertEqual([r.tier1_diffs for r in rows], [0, 91, 0, 0, 0, 0])
        with self.assertRaises(ValueError):
            check_gate(vars(rows[1]))

    def test_missing_work(self):
        for raw, parse in (
            (GATES, discover.parse_gates),
            (ROOTS, lambda s: discover.parse_rsqrt(s, 131084)),
        ):
            for bad in (
                "",
                raw.splitlines()[0],
                raw + "\n" + raw,
                raw.replace("100001", "100000").replace("131084", "131083"),
            ):
                with self.assertRaises(ValueError):
                    parse(bad)
        with self.assertRaises(ValueError):
            discover.parse_rsqrt(ROOTS.replace("1 1 1 3f", "1 1 0 3f"), 131084)

    def test_module_validation(self):
        for bad in ("", "--fresh", "Init", "AsIf..", "AsIf.AbsentCIProbe"):
            with (
                patch.object(discover.subprocess, "run") as run,
                self.assertRaises(ValueError),
            ):
                discover.run_tier3_lean_gate(bad)
            run.assert_not_called()

    def test_module_only(self):
        with (
            patch.object(discover, "compile_and_run_c", return_value=GATES),
            patch.object(
                discover.subprocess, "check_output", return_value="/toolchain\n"
            ),
            patch.object(discover.subprocess, "run") as run,
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
            tempfile.TemporaryDirectory() as folder,
        ):
            p = Path(folder) / "trial.json"
            args = ["--task", "gelu_gate", "--verify-lean", "AsIf", "--json", str(p)]
            failure = subprocess.CalledProcessError(1, "replay")
            for outcome in ([failure], [None, failure]):
                run.side_effect = outcome
                self.assertNotEqual(discover.main(args), 0)
                self.assertFalse(p.exists())
            run.reset_mock(side_effect=True)
            self.assertEqual(discover.main(args), 0)
            self.assertEqual(
                [c.args[0] for c in run.call_args_list],
                [
                    ["make", "proof"],
                    [
                        "lake",
                        "env",
                        "/toolchain/bin/leanchecker",
                        "--fresh",
                        "--verbose",
                        "AsIf",
                    ],
                ],
            )
            self.assertTrue(all(c.kwargs["check"] for c in run.call_args_list))
            for row in json.loads(p.read_text()):
                self.assertIsNone(row["tier3_lean_module"])
                self.assertEqual(row["tier3_status"], "unverified")


def main():
    with tempfile.TemporaryDirectory() as td:
        out_json = Path(td) / "candidates.json"
        subprocess.run(
            [
                sys.executable,
                "-BO",
                str(ROOT / "tools/discover.py"),
                "--task",
                "all",
                "--cegis-iters",
                "10",
                "--json",
                str(out_json),
            ],
            cwd=ROOT,
            check=True,
        )
        validate(json.loads(out_json.read_text()))
        print("Checked sampled root and polynomial errors and six adjacent gate cuts.")


if __name__ == "__main__":
    main()
