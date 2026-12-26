"""Corrupt CI plans and execution records without requiring Lean or vector hardware."""

import contextlib
import hashlib
import io
import json
import re
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

import archives
import unit

with patch.object(sys, "path", [str(Path(__file__).resolve().parents[1]), *sys.path]):
    from tests import check_audit
    from tests.kernels.math64 import run as math64
    from tools import ci, portable_bytes

ROOT = Path(__file__).resolve().parents[1]


def table_report(label, tree):
    # Count the package root as well as its submodules, including import lists.
    count = 1 + len(list((ROOT / tree).rglob("*.lean")))
    return f"{label}: the compiler tables of {count} modules have only known entries"


def cpu(n, flags):
    return f"processor : {n}\nflags : {' '.join(sorted(flags))}\n\n"


class TierTests(unittest.TestCase):
    def test_phony_graph(self):
        # Traces alone cannot distinguish a deleted inner command, an
        # omitted nested target or an unchanged count after substitution.
        src = """SHELL := bash
.SHELLFLAGS := -eu -o pipefail -c

# Files
.PHONY: check portable-kernels portable-proof replay evidence llvm-sweeps unit control probe assembly portable-math64 math portable-images image proof portable-backends proof-real

check: unit portable-math64 portable-images proof

portable-images: image

portable-backends: proof

proof-real: proof
\tcheck-real

proof:
\tcheck-proof

image: proof
\tcheck-image

portable-kernels: control portable-math64

portable-math64: math

math:
	./math

portable-proof: probe

replay: probe

evidence:
\tpython3 -BO read.py

llvm-sweeps: unit

unit:
\tpython3 -BO unit.py

control: | probe
\t./build/a
\t./build/b

probe:
\tcheck

assembly:
\tcompile-only
"""
        with patch.object(ci, "PINS") as pins:
            pins.read_text.return_value = ci.inspect_plan(src)[1]
            tiers, goals = ci.graph(src)
            self.assertEqual(tiers["portable-kernels"], {"control", "probe", "math"})
            self.assertEqual(
                goals,
                {
                    "check": ["unit", "proof"],
                    "portable-kernels": ["control"],
                    "evidence": ["python3 -BO read.py"],
                },
            )
            for old, new in (
                ("check: unit", "check:"),
                ("check: unit portable-math64", "check: unit"),
                ("control: | probe", "control: math | probe"),
                ("math:\n", "math: probe\n"),
                ("image: proof", "image:"),
                ("image: proof", "image: proof probe"),
                ("images: image", "images: image image"),
                ("portable-images proof", "portable-images"),
                ("portable-images proof", "portable-images image proof"),
                ("portable-backends: proof", "portable-backends: probe"),
                ("check-real", "@:"),
                (
                    "portable-kernels: control",
                    "portable-kernels: control portable-math64",
                ),
                ("portable-proof: probe", "portable-proof: assembly"),
                ("replay: probe", "replay:"),
                ("control: | probe", "control:"),
                ("./build/b", ""),
                ("./build/a", "@:"),
                ("./build/a", "-false"),
                ("-eu -o pipefail", "-u"),
                ("# Files\n", "# Files\n.IGNORE:\n\n"),
            ):
                with self.subTest(old=old, new=new), self.assertRaises(ValueError):
                    ci.graph(src.replace(old, new))

    def test_driver_completions(self):
        unit = "Makefile:67: update target 'bench-test' due to: target is .PHONY\n"
        *checks, cmd, done = ci.BY_TARGET["bench-test"]
        other = unit.replace("bench-test", "different")
        ignored = "make: [Makefile:67: bench-test] Error 1 (ignored)\n"
        args, required, marks = ci.plan("unit", {}, [])
        self.assertEqual(args, ["bench-test"])
        with contextlib.redirect_stdout(io.StringIO()):
            noble = "Makefile:67: target 'bench-test' does not exist\n"
            for trace in (unit, noble):
                ci.validate([trace, *checks, cmd, done], required, marks)
                for i in range(len(checks)):
                    with self.assertRaises(ValueError):
                        ci.validate(
                            [trace, *checks[:i], *checks[i + 1 :], cmd, done],
                            required,
                            marks,
                        )
                for bad in (
                    [":"],
                    ["true"],
                    [cmd],
                    [done],
                    [cmd, other, done],
                    [cmd, done, ignored],
                    [cmd, done, noble],
                    [cmd, done, done],
                ):
                    with (
                        self.subTest(trace=trace, bad=bad),
                        self.assertRaises(ValueError),
                    ):
                        ci.validate([trace, *checks, *bad], required, marks)
            for malformed in (
                noble.replace("does not exist", ""),
                noble.replace("target", "update target"),
                unit.replace("update ", ""),
            ):
                with self.assertRaises(ValueError):
                    ci.validate([malformed, *checks, cmd, done], required, marks)
            # Count same-looking summaries under their own driver.
            a, b = "oracle-scalar-regression", "oracle-vector-regression"
            records = [
                unit.replace("bench-test", a),
                *ci.BY_TARGET[a],
                unit.replace("bench-test", b),
                *ci.BY_TARGET[b],
            ]
            ci.validate(records, {a, b}, set())
            records.append(records.pop(2))
            with self.assertRaises(ValueError):
                ci.validate(records, {a, b}, set())

    def test_contradictory_summary(self):
        with contextlib.redirect_stdout(io.StringIO()):
            for target, bogus in (
                ("softmax-sweep", "softmax shifted=1 ties=1 second=0 prev=0"),
                (
                    "oracle-vector-regression",
                    "AVX-512 atanhf packets=3 words=48 wrong=0 planted=1",
                ),
                (
                    "oracle-coverage",
                    "AVX-512 atanhf sample=1686 wrong=0 sweep=4294967296 wrong=3 NEON=4",
                ),
                ("softmax-check", "Native softmax width=49152 unit_rows=0"),
                ("apple-controls", "Metal gap recorder rejected 0 host faults"),
                ("apple-controls", "RN denominators=1 direct_ties=0 scaled_ties=0"),
                ("observations", "Lean matched 0 softmax rows"),
                ("oracle-coverage", "neon: 99 functions on Apple M5 Pro"),
                ("oracle-coverage", "Apple raw reconstruction checked 1 words"),
                ("oracle-coverage", "CUDA words logf=0 sinf=0 other=0"),
                ("observation-oracles", "NaN packet reduced views=0"),
                ("observation-oracles", "Shift guards checked 1 mask family"),
                ("oracle-coverage", "Shift census sites=0"),
                ("evidence-math", "Shift tests vector messages=0"),
                ("oracle-scalar-sample", "Shift refusals policies=0"),
                ("oracle-scalar-sample", "shift controls 0"),
                ("oracle-scalar-sample", "sample entries=0"),
                ("proof-real", "Shift decisions matched 0 merged masks in Lean"),
                ("proof-real", "Shift schedules matched 0 strategies"),
                ("proof-real", "Vector policies matched 0 traces"),
                ("oracle-coverage", "Shift costs masks=0"),
                ("oracle-scalar-sample", "Shift adaptive policies=0"),
            ):
                trace = f"Makefile:1: update target '{target}' due to: target is .PHONY"
                lines = [trace, *ci.BY_TARGET[target]]
                ci.validate(lines, {target}, set())
                for log in (lines + [bogus], [bogus] + lines, lines + [lines[1]]):
                    with (
                        self.subTest(target=target, extra=bogus),
                        self.assertRaises(ValueError),
                    ):
                        ci.validate(log, {target}, set())

    def test_mixed(self):
        all_flags = cpu(0, ci.FEATURES)
        self.assertFalse(ci.missing_features(all_flags))
        for feature in ci.FEATURES:
            second = cpu(1, ci.FEATURES - {feature})
            self.assertEqual(ci.missing_features(all_flags + second), [feature])
        for missing in (
            "",
            "processor: 0\n",
            all_flags + "processor: 1",
            "flags: avx",
            cpu("?", ci.FEATURES),
            all_flags + all_flags,
            cpu(1, set()),
        ):
            self.assertEqual(ci.missing_features(missing), [ci.INCOMPLETE_CPU])
        sparse = all_flags + cpu(3, ci.FEATURES)
        self.assertFalse(ci.missing_features(sparse, required_cpus={3}))
        self.assertEqual(
            ci.missing_features(sparse, required_cpus={1, 3}), [ci.INCOMPLETE_CPU]
        )

    def test_native_fallback(self):
        scalar, softmax = "oracle-scalar-sample", "softmax-sweep"
        both = {scalar, softmax}
        base = {"proof", "doctor", "machine-stops"}
        tiers = {
            "portable-backends": {"proof", "machine-stops"},
            "portable-proof": {"proof", "observations"},
            "portable-kernels": {"softmax-check"},
            "portable-images": {"machine-bytes"},
        }
        portable = set.union(*tiers.values())
        tiers["check"] = portable | base | both | {"bench-test", "packed"}
        flags = {"avx", "fma", "bmi1", "bmi2", "abm"}
        for second, extra in (
            (cpu(1, flags), both),
            (cpu(1, ci.FEATURES - {"avx512_bf16"}), both),
            (cpu(1, {"avx", "fma"}), {softmax}),
            *((cpu(1, flags - {f}), {softmax}) for f in ("abm", "bmi1", "bmi2")),
            (cpu(1, ci.FEATURES - {"avx"}), set()),
            (cpu(1, ci.FEATURES - {"fma"}), set()),
            ("processor: 1", set()),
            ("", set()),
        ):
            missing = ci.missing_features(
                cpu(0, ci.FEATURES) + second, required_cpus={0, 1}
            )
            with self.subTest(missing=missing):
                args, required, marks = ci.plan("native", tiers, missing)
                self.assertEqual(args, ["doctor", "portable-backends", *sorted(extra)])
                self.assertEqual(required, base | extra)
                self.assertEqual(marks, ci.audit_receipts())
                self.assertEqual(
                    ci.native_omissions(tiers, required),
                    sorted({"packed"} | (both - extra)),
                )

    def test_native_fallback_receipts(self):
        # Use the real pinned recipes and summaries without running either ISA.
        recipes = {
            name: digest
            for name, _, digest in (
                row.split() for row in ci.PINS.read_text().splitlines()
            )
        }
        scalar, softmax = "oracle-scalar-sample", "softmax-sweep"
        tiers = {"portable-backends": {"proof"}, "check": {"proof", scalar, softmax}}
        missing = ["avx512f"]
        _, required, marks = ci.plan("native", tiers, missing)
        records = [
            "Makefile:1: target 'doctor' does not exist",
            "Makefile:2: target 'proof' does not exist",
            "as-if: audited 937 theorems",
            table_report("as-if", "AsIf"),
        ]
        for name, folder, prefix in (
            (scalar, "oracle", "Shift refusals policies="),
            (softmax, "observations", "softmax shifted="),
        ):
            source = (ROOT / "tests" / folder / "targets.mk").read_text()
            self.assertIn(f"check: {name}\n", source)
            body = re.findall(rf"^{name}:[^\n]*\n((?:\t.*\n)+)", source, re.MULTILINE)
            self.assertEqual(len(body), 1)
            recipe = "\n".join(line[1:] for line in body[0].splitlines())
            self.assertEqual(hashlib.sha256(recipe.encode()).hexdigest(), recipes[name])
            lines = ci.BY_TARGET[name]
            self.assertTrue(any(line.startswith(prefix) for line in lines))
            records.extend([f"Makefile:3: target '{name}' does not exist", *lines])
            with (
                patch.dict(ci.BY_TARGET, {name: ()}),
                self.assertRaisesRegex(ValueError, "completion records"),
            ):
                ci.plan("native", tiers, missing)
            with self.assertRaisesRegex(ValueError, "fallback target"):
                ci.plan("native", {**tiers, "check": tiers["check"] - {name}}, missing)
        with contextlib.redirect_stdout(io.StringIO()):
            ci.validate(records, required, marks)
            for i in range(len(records)):
                with self.assertRaises(ValueError):
                    ci.validate(records[:i] + records[i + 1 :], required, marks)

    def test_hosted_budget(self):
        for available, cores, threads in (
            (15, 4, 3),
            (13, 3, 3),
            (12.9, 3, 2),
            (8, 4, 1),
            (18, 2, 2),
        ):
            env = {"LEAN_BUILD_THREADS": "3"}
            ci.runner_budget(env, available, cores)
            self.assertEqual(env["LEAN_BUILD_THREADS"], str(threads))
            self.assertEqual(env["LEAN_NUM_THREADS"], str(threads))
        env = {"LEAN_NUM_THREADS": "1", "LEAN_BUILD_THREADS": "2"}
        ci.runner_budget(env, 36, 8)
        self.assertEqual(env, {"LEAN_NUM_THREADS": "1", "LEAN_BUILD_THREADS": "2"})
        for available in (None, 0, 7.99):
            with self.assertRaises(ValueError):
                ci.runner_budget({}, available, 2)

    def test_invariant(self):
        tiers = {
            "portable-proof": {"proof", "portable-objects"},
            "portable-math64": {"arithmetic"},
            "portable-kernels": {"oracle-scalar-regression", "arithmetic"},
            "portable-images": {"proof", "machine-bytes", "machine-bytes32"},
            "portable-backends": {"proof", "machine-stops"},
            "check": {
                "doctor",
                "proof",
                "machine-bytes",
                "machine-bytes32",
                "machine-stops",
                "packed-isa",
                "oracle-scalar-sample",
                "softmax-sweep",
                "arithmetic",
            },
            "evidence": {"evidence-core"},
        }
        goals = {
            "check": [
                "doctor",
                "proof",
                "machine-stops",
                "packed-isa",
                "oracle-scalar-sample",
                "softmax-sweep",
            ],
            "portable-kernels": ["oracle-scalar-regression"],
            "evidence": list(ci.readers()),
        }
        for missing in ([], ["bmi2"]):
            expected = {
                "assemble": {"doctor", "proof", "proof-coverage"},
                "real": {"doctor", "proof", "proof-real"},
                "proofs": tiers["portable-proof"] | {"doctor", "replay"},
                "machine": tiers["portable-images"] | {"doctor"},
                "native": {"doctor", "proof", "machine-stops", "softmax-sweep"}
                if missing
                else set(goals["check"]),
                "kernels": {"doctor", "oracle-scalar-regression"},
                "evidence": tiers["evidence"],
            }
            for suite, targets in expected.items():
                args, required, marks = ci.plan(suite, tiers, missing, goals=goals)
                self.assertEqual(targets, required, suite)
                self.assertNotIn("portable-math64", args)
                self.assertNotIn("arithmetic", args)
                self.assertEqual(
                    "packed-isa" in args, suite == "native" and not missing
                )
                self.assertEqual("REPLAY_SHARD=rest" in args, suite == "proofs")
                if "proof" in required:
                    self.assertIn(
                        ("proof", r"as-if: audited [1-9][0-9]* theorems"), marks
                    )
                    self.assertIn(
                        ci.literal("proof", table_report("as-if", "AsIf")), marks
                    )
            self.assertIn(
                "-march=x86-64",
                " ".join(ci.plan("kernels", tiers, missing, goals=goals)[0]),
            )

    def test_machine_requires_each_outcome(self):
        targets = {"machine-bytes", "machine-bytes32"}
        args, required, marks = ci.plan(
            "machine", {"portable-images": targets | {"proof"}}, ["avx512f"]
        )
        self.assertEqual(args, ["doctor", "portable-images"])
        records = []
        for target in sorted(required):
            records.append(
                f"Makefile:1: update target '{target}' due to: target is .PHONY\n"
            )
            if target == "proof":
                records.append("as-if: audited 937 theorems\n")
                records.append(table_report("as-if", "AsIf"))
            if target in targets:
                self.assertTrue(ci.BY_TARGET[target])
                records.extend(ci.BY_TARGET[target])
        with contextlib.redirect_stdout(io.StringIO()):
            ci.validate(records, required, marks)
            for i in range(len(records)):
                with self.assertRaises(ValueError):
                    ci.validate(records[:i] + records[i + 1 :], required, marks)

    def test_micro_trial_order(self):
        for target, first, wrong in (
            ("x86-micro", "defect no guard:", "64 where only the CPU does"),
            ("arm-micro", "ok extend-sign:", "35 stops, 0 refused"),
        ):
            header = f"Makefile:1: target '{target}' does not exist"
            rows = list(ci.BY_TARGET[target])
            i = next(i for i, row in enumerate(rows) if row.startswith(first))
            with self.subTest(target=target), contextlib.redirect_stdout(io.StringIO()):
                ci.validate([header, *rows], {target}, set())
                with self.assertRaisesRegex(ValueError, "out of order"):
                    moved = [*rows[:i], rows[i + 1], rows[i], *rows[i + 2 :]]
                    ci.validate([header, *moved], {target}, set())
                extra = rows[i].rsplit(", ", 1 if target == "x86-micro" else 2)[0]
                with self.assertRaises(ValueError):
                    ci.validate([header, *rows, f"{extra}, {wrong}"], {target}, set())

    def test_vmath_both_isas(self):
        runs = ci.BY_TARGET["vmath"]
        self.assertEqual(len(runs), 36)
        self.assertEqual(sum(" inputs=" in row for row in runs), 20)
        log = ["Makefile:1: target 'vmath' does not exist", *runs]
        with contextlib.redirect_stdout(io.StringIO()):
            ci.validate(log, {"vmath"}, set())
            for i in range(1, len(log)):
                with self.assertRaises(ValueError):
                    ci.validate(log[:i] + log[i + 1 :], {"vmath"}, set())
            for damaged in (
                [row for row in log if "avx512" not in row],
                log + ["AVX-512 kernels built but NOT RUN: this CPU has none"],
                log + ["tanhf avx512 inputs=4206629 wrong=1"],
                log + ["found: geluf avx2, no tie constant: 0 words wrong"],
            ):
                with self.assertRaises(ValueError):
                    ci.validate(damaged, {"vmath"}, set())

    def test_math64_isa(self):
        tiers = {"portable-math64": set(ci.math64_record.TARGETS)}
        for missing in (["fma"], ["avx"], ci.missing_features("")):
            with self.assertRaisesRegex(ValueError, "AVX and FMA"):
                ci.plan("math64", tiers, missing, "1/3")
        self.assertEqual(
            ci.plan("math64", tiers, ["avx512f"]), ci.plan("math64", tiers, [])
        )

    def test_translation_and_defect_reports(self):
        for target, expected in {
            "oracle-lean-source": 2,
            "oracle-lean-source64": 2,
            "oracle-lean-defined64": 2,
            "oracle-lean-core": 2,
            "oracle-lean-core64": 1,
            "oracle-cbrt-shift": 3,
            "oracle-port-controls": 2,
            "machine-defects": 1,
        }.items():
            rows = ci.BY_TARGET[target]
            self.assertEqual(len(rows), expected)
            log = [f"Makefile:1: target '{target}' does not exist", *rows]
            with contextlib.redirect_stdout(io.StringIO()):
                ci.validate(log, {target}, set())
                for i in range(1, len(log)):
                    different = re.sub(r"[0-9]+", "0", log[i], count=1)
                    for forged in (
                        log[:i] + log[i + 1 :],
                        log + [log[i]],
                        log + [different],
                    ):
                        with self.assertRaises(ValueError):
                            ci.validate(forged, {target}, set())

    def test_math64_partition(self):
        kinds = {
            "oracle-math64": ["mpfr"],
            "oracle-math64-defects": ["defect"],
            "oracle-math64-sanitize": ["sanitized", "undefined"],
            "oracle-math64-modes": ["environments", "modes"],
        }
        leaves = set(kinds)
        panels = json.loads(ci.math64_record.ARCHIVE.read_bytes())["runs"]
        for target, expected in kinds.items():
            self.assertEqual([s.split()[1] for s in ci.BY_TARGET[target]], expected)
        tiers = {"portable-math64": leaves}
        with (
            patch.dict(ci.BY_TARGET, {"oracle-math64-modes": ()}),
            self.assertRaisesRegex(ValueError, "completion records"),
        ):
            ci.plan("math64", tiers, [], "1/3")
        seen = []
        for part in range(1, 4):
            args, required, marks = ci.plan("math64", tiers, [], f"{part}/3")
            self.assertEqual(set(args), required)
            self.assertGreater(len(required), 1)
            seen.extend(args[1:])
            records = [
                f"Makefile:1: update target '{a}' due to: target is .PHONY\n"
                for a in args
            ]
            lines = []
            essential = []
            for trace, name in zip(records, args, strict=True):
                essential.append(len(lines))
                lines.append(trace)
                for kind in kinds.get(name, []):
                    essential.extend(
                        (len(lines), len(lines) + 1, len(lines) + len(panels[kind]) - 1)
                    )
                    lines.extend(panels[kind])
            with contextlib.redirect_stdout(io.StringIO()):
                ci.validate(lines, required, marks)
                for i in essential:
                    with self.assertRaises((ValueError, SystemExit)):
                        ci.validate(lines[:i] + lines[i + 1 :], required, marks)
        self.assertCountEqual(seen, leaves)
        for bad in ("0/3", "2/5", "3/1", "a/b"):
            with self.assertRaises(ValueError):
                ci.plan("math64", tiers, [], bad)

    def test_math64_binds_worker_results(self):
        log = ci.math64_record
        panels = json.loads(log.ARCHIVE.read_bytes())["runs"]
        for target, kinds in log.TARGETS.items():
            trace = f"Makefile:1: update target '{target}' due to: target is .PHONY"
            body = [s for k in kinds for s in panels[k]]
            for bad in (
                ci.BY_TARGET[target],
                body + body[-1:],
                [*body[:2], body[1], *body[3:]],
            ):
                with (
                    self.subTest(target=target),
                    contextlib.redirect_stdout(io.StringIO()),
                    self.assertRaises((ValueError, SystemExit)),
                ):
                    ci.validate([trace, *bad], {target}, set())
        # A duplicate result can keep the exact digest of the requested edits.
        cmd, first, *other, receipt = panels["defect"]
        with (
            contextlib.redirect_stdout(io.StringIO()),
            self.assertRaisesRegex(ValueError, "edit"),
        ):
            ci.validate(
                [
                    "Makefile:1: update target 'oracle-math64-defects' due to: target is .PHONY",
                    cmd,
                    *([first] * (len(other) + 1)),
                    receipt,
                ],
                {"oracle-math64-defects"},
                set(),
            )

    def test_math64_exit_attribution(self):
        log = ci.math64_record
        panels = json.loads(log.ARCHIVE.read_bytes())["runs"]
        body = [
            s.replace(" / LeakSanitizer)", " / counter only)").replace(
                "WARNING:", "==2342==WARNING:"
            )
            for s in panels["sanitized"] + panels["undefined"]
        ]
        target = "oracle-math64-sanitize"
        counts = log.check_live(target, body)["undefined"]
        self.assertEqual(counts["counter"], 3)
        self.assertNotIn("leak", counts)
        for old, new in (
            ("counter only", ""),
            ("764629 arrays", "764628 arrays"),
            ("WARNING:", ""),
        ):
            with self.assertRaises(ValueError):
                log.check_live(target, [s.replace(old, new) for s in body])

    def test_math_reference_reports(self):
        for target in ("oracle-second", "oracle-filters"):
            trace = f"Makefile:1: update target '{target}' due to: target is .PHONY"
            lines = [trace, *ci.BY_TARGET[target]]
            with contextlib.redirect_stdout(io.StringIO()):
                ci.validate(lines, {target}, set())
                for i, row in enumerate(lines[1:], 1):
                    bad = re.sub(r"\d+", "0", row, count=1)
                    self.assertNotEqual(row, bad)
                    for fault in (
                        lines[:i] + lines[i + 1 :],
                        [*lines, row],
                        [*lines, bad],
                    ):
                        with (
                            self.subTest(target=target, fault=fault),
                            self.assertRaises(ValueError),
                        ):
                            ci.validate(fault, {target}, set())

    def test_backend_receipts(self):
        for target in ("tpu-text", "ptx64-text", "ptx64-record"):
            trace = f"Makefile:1: update target '{target}' due to: target is .PHONY"
            lines = [trace, *ci.BY_TARGET[target]]
            with contextlib.redirect_stdout(io.StringIO()):
                ci.validate(lines, {target}, set())
                for i in range(1, len(lines)):
                    with self.assertRaises(ValueError):
                        ci.validate(lines[:i] + lines[i + 1 :], {target}, set())

    def test_math64_ancillary_failures(self):
        ok = "cbrt: 0 of 6053102 inputs differ\n"
        rate = "cbrt: 1001 of 1980250 guesses missed, limit 1000\n"
        leak = "cbrt: 17 arrays of limbs are not free\n"
        for wanted, evidence in (("leak", leak), ("guesses", rate)):
            self.assertTrue(math64.observed_failure("cbrt", 1, ok + evidence, wanted))
            self.assertFalse(math64.observed_failure("cbrt", 1, ok + evidence))
            for text in (
                ok,
                evidence,
                ok + evidence * 2,
                ok + evidence.replace("cbrt", "hypot"),
                ok.replace("0 of", "1 of") + evidence,
                ok + rate.replace("1001", "1000"),
                ok + rate.replace("1001", "1980251"),
                ok + rate.replace("1980250", "2000"),
                ok + rate.replace("limit 1000", "limit 0"),
                ok + leak.replace("17", "0"),
                ok + leak.replace("17", "-1"),
            ):
                self.assertFalse(math64.observed_failure("cbrt", 1, text, wanted), text)
            for status in (0, 2, -1):
                self.assertFalse(
                    math64.observed_failure("cbrt", status, ok + evidence, wanted)
                )
        clean = ok + rate.replace("1001", "154")
        self.assertEqual(
            math64.totals(["cbrt"], [(0, clean)], False), {"cbrt": (6053102, 0)}
        )
        for text in (
            ok,
            ok + rate,
            ok + rate * 2,
            clean + leak,
            clean.replace("1980250", "154"),
            ok + "cbrt: 0 of 1 guesses missed, limit 0\n",
        ):
            with self.assertRaises(ValueError):
                math64.totals(["cbrt"], [(0, text)], False)

    def test_math64_attribution(self):
        where = "stopped at the input exp10(0), rounding downward\n"
        wanted = "out of bounds"
        ub = f"/tmp/kernels/math64/exp10.h:1:2: runtime error: index 3 {wanted}\n"
        self.assertTrue(math64.diagnosis("exp10", 1, where, ub, wanted, True))
        for code, text, report in (
            (2, where, ub),
            (1, where * 2, ub),
            (1, where.replace("exp10", "exp"), ub),
            (1, where.replace("exp10(0)", "nothing()"), ub),
            (1, where.replace("downward", "to nearest"), ub),
            (1, where.replace("downward", "unknown"), ub),
            (1, where.replace("downward", "upward"), ub),
            (1, where.replace("(0)", "(0, 0)"), ub),
            (1, where.replace("(0)", "(00)"), ub),
            (1, where.split(",")[0], ub),
            (1, where, ub * 2),
            (1, where, ub.replace("runtime error:", "warning:")),
            (1, where, ub.replace("out of bounds", "overflow") + f"  #1 in {wanted}"),
            (1, where, ub + "==1==ERROR: AddressSanitizer: unrelated"),
        ):
            self.assertIsNone(
                math64.diagnosis("exp10", code, text, report, wanted, True)
            )
        self.assertIsNone(math64.diagnosis("exp10", 1, where, ub, wanted, False))
        address = "==2==ERROR: AddressSanitizer: heap-use-after-free on address 0x1\n"
        self.assertTrue(
            math64.diagnosis(
                "ln_side",
                1,
                "stopped at the input ln_side(0, 0, 0, 200000000000000, 7f, 200000000000000, fffffbcd)",
                address,
                "heap-use-after-free",
                False,
            )
        )
        leak = (
            "ln_side: 0 of 44 inputs differ\nln_side: 4 arrays of limbs are not free\n"
        )
        msg = "arrays of limbs are not free"
        self.assertTrue(math64.diagnosis("ln_side", 1, leak, "", msg, False))
        self.assertIsNone(math64.diagnosis("ln_side", 1, leak, ub, msg, False))
        lsan = "==222==ERROR: LeakSanitizer: detected memory leaks\n"
        self.assertEqual(
            math64.diagnosis("ln_side", 1, leak, lsan, msg, False), "at exit"
        )
        for output, error in (
            (leak + "stopped at the input ln_mantissa(1, 3)\n", lsan),
            (leak, lsan + lsan),
            (leak, lsan + ub),
            (leak, "unrelated failure"),
            (leak.replace("4 arrays", "0 arrays"), lsan),
            (leak.replace("0 of", "1 of"), lsan),
        ):
            self.assertIsNone(math64.diagnosis("ln_side", 1, output, error, msg, False))

    def test_math64_watchdog(self):
        alert = math64.WATCHDOG
        stall = f"{alert}\nstopped at the input atan2_slow(1, 800001, 4d10a43d)\n"
        self.assertTrue(math64.diagnosis("atan2f", 1, stall, "", alert, True))
        for text in (
            stall.replace("atan2_slow", "atan2f"),
            stall.replace("1, 800001, 4d10a43d", "1"),
            stall.replace("4d10a43d", "ffffffff"),
            alert,
            stall.rstrip() + ", rounding upward\n",
            stall * 2,
        ):
            self.assertIsNone(math64.diagnosis("atan2f", 1, text, "", alert, True))
        self.assertIsNone(math64.diagnosis("atan2f", 1, stall, "aborted", alert, True))
        self.assertIsNone(math64.diagnosis("atan2f", 1, stall, "", alert, False))

    def test_math64_compiler(self):
        diagnostic = (
            "/tmp/kernels/math64/limbs.h:28:50: error: variable 'rest' may be "
            "uninitialized when used here [-Werror,-Wconditional-uninitialized]\n"
        )
        self.assertTrue(math64.uninitialized("limbs.h", 1, diagnostic))
        for text in (
            diagnostic * 2,
            diagnostic.replace("rest", "other"),
            diagnostic.replace("limbs", "base"),
            "error: uninitialized file",
        ):
            self.assertFalse(math64.uninitialized("limbs.h", 1, text))

    def test_math64_reports(self):
        ok = "acos: 0 of 5 inputs differ\n"
        fail = "acos: 2 of 5 inputs differ\n"
        self.assertTrue(math64.observed_failure("acos", 1, fail))
        for report in (
            ok + "acos: 1 arrays of limbs are not free\n",
            "acos: the results differ from 20 of 40 guesses",
            fail + fail,
            fail.replace("acos", "asin"),
            fail.replace("2 of", "6 of"),
            fail + "acos: runtime error: invalid shift",
            fail + "stopped at the input acos(0)",
        ):
            self.assertFalse(math64.observed_failure("acos", 1, report))
        for status in (0, -1, 2):
            self.assertFalse(math64.observed_failure("acos", status, fail))
        modes = "acos: 3 inputs in each of 8 environments\n"
        self.assertEqual(
            math64.totals(["acos"], [(0, ok + modes)], True), {"acos": (5, 3)}
        )
        for report in (
            ok,
            modes,
            ok + modes * 2,
            ok + modes.replace("8", "7"),
            ok + modes.replace("3", "6"),
            fail + modes,
        ):
            with self.assertRaises(ValueError):
                math64.totals(["acos"], [(0, report)], True)

    def test_sweeps(self):
        names = set(ci.SWEEPS)
        self.assertEqual((len(names), sum(ci.SWEEPS.values())), (31, 336))
        tiers = {"llvm-sweeps": names}
        for wrong in (names - {"rsqrt-native"}, names | {"proof"}):
            with self.assertRaisesRegex(ValueError, "sweep inventory"):
                ci.plan("sweeps", {"llvm-sweeps": wrong}, [])
        parts = [
            ci.plan("sweeps", tiers, [], f"{i}/6")[1] - {"doctor"} for i in range(1, 7)
        ]
        self.assertEqual(set().union(*parts), names)
        self.assertEqual(sum(map(len, parts)), len(names))
        for bad in ("0/3", "4/3", "1/32", "1", "a/b"):
            with self.assertRaises(ValueError):
                ci.plan("sweeps", tiers, [], bad)
        for target in names:
            trace = f"llvm/targets.mk:1: update target '{target}' due to: target is .PHONY\n"
            good = [line + "\n" for line in ci.BY_TARGET[target]]
            with contextlib.redirect_stdout(io.StringIO()):
                ci.validate([trace, *good], {target}, set())
                for i in range(len(good)):
                    with self.assertRaises(ValueError):
                        ci.validate([trace, *good[:i], *good[i + 1 :]], {target}, set())

    def test_sweep_substitutions(self):
        trace = "llvm/targets.mk:1: update target 'exp10log10-native' due to: target is .PHONY\n"
        transform = "LLVM sweep exp10log10-native transformed=9 constant=1 f64=0\n"
        count = "LLVM sweep exp10log10-native inputs=4294967296 kernels=10 comparisons=42949672960\n"

        def check(*lines):
            with contextlib.redirect_stdout(io.StringIO()):
                ci.validate([trace, *lines], {"exp10log10-native"}, set())

        check(transform, count)
        for bad in (
            [transform, "a-native: 0 / 0 diffs (short) PASS\n"],
            [transform, count, count],
            [transform, count, count.replace("kernels=10", "kernels=11")],
            [transform, count.replace("exp10log10", "acosh")],
            [transform, count.replace("inputs=4294967296", "inputs=0")],
            [transform, count.replace("comparisons=42949672960", "comparisons=1")],
            [transform.replace("9 constant=1", "10 constant=0"), count],
            [transform.replace("f64=0", "f64=1"), count],
            [transform, trace.replace("exp10log10", "acosh"), count],
        ):
            with self.assertRaises(ValueError):
                check(*bad)

    def test_replay(self):
        tiers = {"replay": {"replay", "proof"}}
        args, required, marks = ci.plan("replay", tiers, [], "2/6")
        self.assertEqual(args, ["doctor", "REPLAY_SHARD=2/6", "replay"])
        self.assertEqual(required, {"doctor", "replay"})
        for bad in ("0/6", "7/6", "1", "a/b", "-1/6"):
            with self.assertRaises(ValueError):
                ci.plan("replay", tiers, [], bad)
        traces = [
            "Makefile:1: update target 'doctor' due to: target is .PHONY\n",
            "Makefile:1: update target 'replay' due to: target is .PHONY\n",
        ]
        good = ci.replay_receipt("2/6") + "\n"
        with contextlib.redirect_stdout(io.StringIO()):
            run = [*traces, good]
            ci.validate(run, required, marks)
            for bad in (
                [good, *traces],
                [traces[0], good, traces[1]],
                [*run, good],
                [*run, "as-if: audited 1 theorems"],
                [*run, "FAIL replay AsIf.Missing (rc=1):"],
            ):
                with self.assertRaises(ValueError):
                    ci.validate(bad, required, marks)
            for bad_line in (
                good.replace("shard 2/6", "shard 1/6"),
                good.replace("0 failed", "1 failed"),
                good.split(" sha256=")[0],
                re.sub(r"sha256=.+", "sha256=" + "0" * 64, good),
                re.sub(r"replayed \d+/", "replayed 0/", good),
                re.sub(r"replayed \d+/", "replayed 1/", good),
                re.sub(r"/\d+ modules", "/2 modules", good),
            ):
                for bad in ([*traces, bad_line], [*run, bad_line], [bad_line, *run]):
                    with self.assertRaises(ValueError):
                        ci.validate(bad, required, marks)

    def test_real(self):
        args, required, marks = ci.plan("real", {}, [])
        self.assertEqual(args, ["doctor", "proof-real"])
        doctor, proof, real = (
            f"Makefile:1: target '{name}' does not exist\n"
            for name in ("doctor", "proof", "proof-real")
        )
        audit = "as-if: audited 97961 theorems\n"
        real_audit = "as-if-real: audited 11890 theorems\n"
        root_tables = table_report("as-if", "AsIf")
        tables = table_report("as-if-real", "real/AsIfReal")

        # The real audit checks the public translations in Math64.Source.
        # Require the generated definitions and public table to agree.
        source = ROOT / "AsIf/Math64/Source"
        functions = [
            name
            for path in source.glob("*.lean")
            for name in re.findall(r"(?m)^def (as_if_\w+_cr)\b", path.read_text())
        ]
        entries = re.findall(
            r'\("(as_if_\w+_cr)",', (source / "Table.lean").read_text()
        )
        self.assertCountEqual(functions, entries)
        self.assertEqual(len(set(entries)), len(entries))
        defined = f"as-if-real: C defines every operation of {len(functions)} functions"
        defects = sum(marker is not None for _, marker in check_audit.OTHER)
        controls = [
            "proof coverage rejected a missing root, missing imports on disk and an orphan",
            f"the audit found other code for a definition in {defects} modules",
        ]
        self.assertEqual(ci.BY_TARGET["proof-coverage"], tuple(controls))
        wrong = "the audit found a proof of defined C with a hypothesis and one that is missing"
        checked = "Cube root checked 10 equal-word guard changes, their passing controls and 2 uninitialized reads"
        questions = (
            "Shift decisions matched 21 merged masks in Lean and rejected 3 changes"
        )
        schedules = (
            "Shift schedules matched 3 Lean strategies and rejected 3 branch swaps"
        )
        policies = "Vector policies matched 6 traces and 12 Lean paths, separated 6 hidden edits and 6 mode swaps"
        replay = ci.replay_shards.real_receipt(ci.replay_shards.real_modules()) + "\n"
        lines = [
            doctor,
            proof,
            audit,
            root_tables,
            real,
            real_audit,
            tables,
            defined,
            *controls,
            wrong,
            replay,
            checked,
            schedules,
            questions,
            policies,
        ]
        with contextlib.redirect_stdout(io.StringIO()):
            ci.validate(lines, required, marks)
            for i in range(len(lines)):
                with self.assertRaises(ValueError):
                    ci.validate(lines[:i] + lines[i + 1 :], required, marks)
            for record in (
                audit,
                root_tables,
                real_audit,
                tables,
                defined,
                *controls,
                wrong,
                replay,
                checked,
                schedules,
                questions,
                policies,
            ):
                moved = lines.copy()
                moved.remove(record)
                # Both targets run Lean. A line under the other audit
                # cannot stand in for the missing report.
                other = real if record in (audit, root_tables) else proof
                moved.insert(moved.index(other) + 1, record)
                with self.assertRaises(ValueError):
                    ci.validate(moved, required, marks)
            for record in (
                root_tables,
                tables,
                defined,
                controls[-1],
                checked,
                policies,
            ):
                for replacement in ("0", "1"):
                    changed = re.sub(r"\d+", replacement, record)
                    for bad in (
                        [*lines, changed],
                        [changed if s == record else s for s in lines],
                    ):
                        with (
                            self.subTest(receipt=changed),
                            self.assertRaises(ValueError),
                        ):
                            ci.validate(bad, required, marks)
            for bad in (
                [*lines, "as-if-real: audited 0 theorems\n"],
                [*lines, real_audit],
                [*lines, replay],
                [*lines, "failed replay AsIfReal.A through AsIfReal.B"],
                [*lines, replay.replace("sha256=", "sha256=0")],
                [*lines, "replayed 1/1 modules of AsIf (shard rest, 0 failed)"],
            ):
                with self.assertRaises(ValueError):
                    ci.validate(bad, required, marks)

    def test_archive_receipt(self):
        # Cheap enough for the unit tier. A new measurement may pass its
        # dedicated reader even though the whole-tree manifest is stale.
        cmd = "python3 -BO benchmarks/archives.py"
        receipt = {cmd: ci.readers()[cmd]}
        with (
            patch.object(sys, "argv", ["archives.py"]),
            contextlib.redirect_stdout(io.StringIO()) as captured,
        ):
            archives.main()
        ci.check_readers([cmd + "\n", *captured.getvalue().splitlines(True)], receipt)

    def test_byte_bindings(self):
        # A count can stay correct after exchanging two kernel names, or
        # after adding a new check and losing a different one.
        source = Path(__file__).resolve().parents[1] / "kernels/targets.mk"
        recipes = source.read_text()
        records = portable_bytes.bindings(recipes)
        first, second = [s for arch, _, s, _ in records if arch == "X86"][:2]
        swapped = re.sub(
            rf"\b({first}|{second})\b",
            lambda m: second if m[0] == first else first,
            recipes,
        )
        with self.assertRaises(ValueError):
            portable_bytes.bindings(swapped)
        for change in ("$(BINS)", "build/packed-isa", "../arbitrary"):
            with self.assertRaises(ValueError):
                portable_bytes.collect(recipes.replace("build/test-schedules", change))

    def test_reader_membership(self):
        commands = list(ci.readers())
        self.assertEqual(ci.readers(commands[::-1]), ci.readers())
        args, _, _ = ci.plan(
            "evidence",
            {"evidence": {"evidence-math"}},
            [],
            goals={"evidence": commands},
        )
        self.assertEqual(args, ["-j1", "-k", "evidence"])

        # With parallel --trace, Make can announce a second target even
        # before the first command is echoed. Reader digests still agree.
        headers = [
            f"Makefile:1: update target 'evidence-{name}' due to: target is .PHONY\n"
            for name in ("math", "records")
        ]
        output = "Shift census verified"
        block = [commands[0] + "\n", output + "\n"]
        digest = {commands[0]: hashlib.sha256(block[-1].encode()).hexdigest()}
        owners = {"evidence-math": (output,), "evidence-records": ()}
        with (
            patch.object(ci, "BY_TARGET", owners),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            ci.validate([headers[0], *block, headers[1]], set(owners), digest)
            with self.assertRaisesRegex(ValueError, "target output"):
                ci.validate([*headers, *block], set(owners), digest)
        for damaged, reason in (
            (commands[1:], "missing"),
            ([*commands, commands[0]], "duplicate"),
            ([commands[1], *commands[1:]], "duplicate"),
            ([commands[0] + " --other", *commands[1:]], "extra"),
        ):
            with self.assertRaisesRegex(ValueError, reason + r"=\['python3 "):
                ci.plan(
                    "evidence",
                    {"evidence": {"evidence-core"}},
                    [],
                    goals={"evidence": damaged},
                )
        with self.assertRaisesRegex(ValueError, "missing evidence check plan"):
            ci.plan("evidence", {}, [])

    def test_deleted_reader(self):
        targets = [
            f"Makefile:1: update target 'evidence-{i}' due to: target is .PHONY\n"
            for i in range(2)
        ]
        commands = list(ci.readers())
        reports = [f"reader {i} verified\n" for i in range(len(commands))]
        marks = {
            cmd: hashlib.sha256(out.encode()).hexdigest()
            for cmd, out in zip(commands, reports, strict=True)
        }
        chunks = [[cmd + "\n", out] for cmd, out in zip(commands, reports, strict=True)]

        def check(parts):
            with contextlib.redirect_stdout(io.StringIO()):
                ci.validate(
                    [*targets, *(line for chunk in parts for line in chunk)],
                    {"evidence-0", "evidence-1"},
                    marks,
                )

        check(chunks)
        check(reversed(chunks))
        for i in range(len(commands)):
            for change in (
                [],
                [chunks[i][:1]],
                [chunks[i], chunks[i]],
                [[chunks[i][0], "reader failed\n"]],
            ):
                with self.assertRaises(ValueError):
                    check(chunks[:i] + change + chunks[i + 1 :])
        with self.assertRaises(ValueError):
            check([chunk[:1] for chunk in chunks])

    def test_recipe_failure(self):
        # A lost child status can leave every outer completion intact.
        trace = "Makefile:1: update target 'test' due to: target is .PHONY\n"
        for label in ("make", "make[1]"):
            err = label + ": *** [Makefile:2: child] Error 1\n"
            for marks in ({("test", "complete")}, {"python3 -BO child": "0" * 64}):
                with (
                    self.subTest(label=label, marks=marks),
                    contextlib.redirect_stdout(io.StringIO()),
                    self.assertRaisesRegex(ValueError, "child.*Error 1"),
                ):
                    ci.validate([trace, err, "complete\n"], {"test"}, marks)

    def test_receipts(self):
        good = [
            "Makefile:1: update target 'proof' due to: target is .PHONY\n",
            "as-if: audited 40 theorems\n",
            table_report("as-if", "AsIf"),
        ]
        audit = ci.audit_receipts()
        with contextlib.redirect_stdout(io.StringIO()):

            def verify(lines):
                ci.validate(lines, {"proof"}, audit)

            verify(good)
            for bad in (
                [],
                good[1:],
                good[:-1],
                good * 2,
                [good[0], "as-if: audited 0 theorems\n", good[2]],
                [good[1], good[0], good[2]],
                [*good, good[1]],
                [*good, "as-if: audited 0 theorems\n"],
                [*good, "as-if: audited 5 theorems\n"],
                [*good, "as-if-real: audited 7 theorems\n"],
                [*good, "replaying CheckBFOne with --fresh\n"],
                good + ["fixed: skipped (requires AVX-512 F/DQ/BF16)"],
                good + ["skipping hardware residuals (FMA unavailable)"],
                good + ["SKIP"],
                good + ["SKIP: backend unavailable"],
            ):
                with self.assertRaises(ValueError):
                    verify(bad)

            # The rest replay and fresh certificate checks run under
            # different Make targets in the same portable proof suite.
            tiers = {
                "portable-proof": {
                    "proof",
                    "portable-objects",
                    "bfone-cross-replay",
                    "frozen-proof",
                    "observation-replay",
                }
            }
            _, targets, marks = ci.plan("proofs", tiers, [])
            replay = ci.replay_receipt("rest")
            _, observations = ci.replay_shards.observation_plan()
            fresh = [
                f"replaying CheckBF{name} with --fresh"
                for name in ("One", "OneRow", "Pack", "PackRow")
            ]
            source = Path(__file__).resolve().parents[1] / "kernels/targets.mk"
            bindings = portable_bytes.bindings(source.read_text())
            counts = {
                arch: sum(name == arch for name, *_ in bindings)
                for arch in portable_bytes.ARCH_ELF
            }
            objects = f"Lean vs ELF objects {counts}, single-bit control rejected (no execution)"
            extraction, *executions = ci.BY_TARGET["portable-objects"]
            launch = "python3 -BO tools/portable_bytes.py"
            child = "kernels/targets.mk:1: target 'build/adamw_moments-x86_64.o' does not exist"
            records = [
                "Makefile:1: target 'doctor' does not exist",
                *good,
                "tools/ci.mk:1: target 'portable-objects' does not exist",
                extraction,
                launch,
                child,
                *executions,
                objects,
                "experiments/odd/bfone.mk:1: target 'bfone-cross-replay' does not exist",
                *ci.BY_TARGET["bfone-cross-replay"],
                *fresh,
                "llvm/targets.mk:1: target 'frozen-proof' does not exist",
                *ci.BY_TARGET["frozen-proof"],
                "tests/observations/targets.mk:1: target 'observation-replay' does not exist",
                observations,
                "Makefile:1: target 'replay' does not exist",
                replay,
            ]
            ci.validate(records, targets, marks)
            ci.validate([line for line in records if line != child], targets, marks)
            for bad in (
                [*records, replay.replace("0 failed", "1 failed")],
                [line for line in records if line != observations],
                [line.replace("sha256=", "sha256=0") for line in records],
                [*records, fresh[0]],
                [
                    *records,
                    "CheckFrozen audited 67 original and 32 split refinements and 4 split evaluations",
                ],
                [*records, "replaying CheckFrozen"],
                [
                    line
                    for line in records
                    if not line.startswith("CheckFrozen rejected ")
                ],
                [*records, "CheckFrozen rejected 4 altered theorem statements"],
                [
                    line
                    for line in records
                    if line != "replaying CheckFrozen with --fresh"
                ],
                [*records, fresh[0].removesuffix(" with --fresh")],
                [*records, "CheckBFOne: audited 0 certificates and 0 helpers"],
                [*records, "Lean vs ELF objects {}, no control"],
                [line for line in records if line != launch],
                *([line for line in records if line != x] for x in executions),
                [*records, executions[0]],
                [
                    *records,
                    "ELF contracts checked 93 byte statements and 42 decoded lists",
                ],
                [*records, "replaying CheckObjects"],
                [*records, "CheckObjects rejected 4 altered theorem statements"],
                [
                    line.replace("44 final returns", "43 final returns")
                    for line in records
                ],
                [*records, "replaying LeafContracts with --fresh"],
                [
                    *records[: records.index(child)],
                    "replaying Wrong",
                    *records[records.index(child) :],
                ],
                [line.replace("adamw_moments", "unexpected") for line in records],
                [re.sub(r"'X86': \d+", "'X86': 0", line) for line in records],
                [
                    line.replace(fresh[-1], fresh[-1] + " with unexpected suffix")
                    for line in records
                ],
                [*records[:-4], "replaying Wrong with --fresh", *records[-4:]],
                [*records[:-2], "replaying Wrong", *records[-2:]],
            ):
                with self.assertRaises(ValueError):
                    ci.validate(bad, targets, marks)
            for report in (
                objects,
                *executions,
                replay,
                observations,
                *fresh,
                *ci.BY_TARGET["bfone-cross-replay"],
                *ci.BY_TARGET["frozen-proof"],
            ):
                moved = records.copy()
                moved.remove(report)
                moved.insert(1, report)
                with self.assertRaises(ValueError):
                    ci.validate(moved, targets, marks)


class DiscoveryTests(unittest.TestCase):
    def test_standalone_inventory(self):
        test = "test_lean_defined64.Planted.test_cbrt_zero"
        row = "oracle." + test
        self.assertEqual(unit.standalone([row]), {"lean_defined64": ("oracle", [test])})
        for bad in (
            [row, row],
            ["tools." + test, row],
            [row, "tools." + test],
            ["oracle.bad.Planted.test_foo"],
            [row + ".more"],
        ):
            with self.subTest(rows=bad), self.assertRaises(ValueError):
                unit.standalone(bad)

    def test_missing_translator_case(self):
        folder, expected = unit.STANDALONE["lean_defined64"]
        module = "test_lean_defined64"
        path = ROOT / "tests" / folder
        with patch.object(sys, "path", [str(path), *sys.path]):
            tests = __import__(module)
        loader = unittest.TestLoader()
        actual = loader.loadTestsFromModule(tests)
        self.assertEqual(sorted(unit.cases(actual)), expected)
        for cls, method in (
            (tests.Planted, "test_cbrt_zero"),
            (tests.Evaluated, "test_no_index"),
        ):
            with patch.object(cls, method, None):
                reduced = loader.loadTestsFromModule(tests)
            with self.assertRaisesRegex(ValueError, method):
                unit.verify(reduced, {module}, inventory=expected)

    def test_fail_closed(self):
        class Case(unittest.TestCase):
            def test_ok(self):
                self.assertTrue(True)

            def test_skip(self):
                self.skipTest("deliberate")

            @unittest.expectedFailure
            def test_known(self):
                self.fail("deliberate")

            def run(self, result=None):
                result = super().run(result)
                if result is not None and self.id().endswith(".test_stop"):
                    result.stop()
                return result

            def test_stop(self):
                self.assertTrue(True)

        def run(names, modules=None):
            unit.verify(
                unittest.TestSuite(Case(name) for name in names),
                {__name__} if modules is None else modules,
                io.StringIO(),
            )

        run(["test_ok"])
        with self.assertRaisesRegex(ValueError, "unit identities changed"):
            ok = Case("test_ok")
            unit.verify(
                unittest.TestSuite([ok]),
                {__name__},
                io.StringIO(),
                inventory=sorted([ok.id(), __name__ + ".Vanished.test_needed"]),
            )
        with self.assertRaises(ValueError):
            run(["test_ok"], {__name__, "missing"})
        for names in (
            [],
            ["test_ok"] * 2,
            ["test_skip"],
            ["test_known"],
            ["test_stop", "test_ok"],
        ):
            with self.assertRaises(ValueError):
                run(names)
