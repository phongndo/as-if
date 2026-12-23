"""Corrupt CI plans and execution records without requiring Lean or vector hardware."""

import contextlib
import hashlib
import io
import re
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

import archives
import unit

with patch.object(sys, "path", [str(Path(__file__).resolve().parents[1]), *sys.path]):
    from tools import ci, portable_bytes


def cpu(n, flags):
    return f"processor : {n}\nflags : {' '.join(sorted(flags))}\n\n"


class TierTests(unittest.TestCase):
    def test_phony_graph(self):
        # Traces alone cannot distinguish a deleted inner command, an
        # omitted nested target or an unchanged count after substitution.
        src = """SHELL := bash
.SHELLFLAGS := -eu -o pipefail -c

# Files
.PHONY: check portable-kernels portable-proof replay evidence llvm-sweeps unit control probe assembly

check: unit

portable-kernels: control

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
            self.assertEqual(ci.graph(src)["portable-kernels"], {"control", "probe"})
            for old, new in (
                ("check: unit", "check:"),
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
        cmd, done = ci.BY_TARGET["bench-test"]
        other = unit.replace("bench-test", "different")
        ignored = "make: [Makefile:67: bench-test] Error 1 (ignored)\n"
        args, required, marks = ci.plan("unit", {}, [])
        self.assertEqual(args, ["bench-test"])
        with contextlib.redirect_stdout(io.StringIO()):
            noble = "Makefile:67: target 'bench-test' does not exist\n"
            for trace in (unit, noble):
                ci.validate([trace, cmd, done], required, marks)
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
                        ci.validate([trace, *bad], required, marks)
            for malformed in (
                noble.replace("does not exist", ""),
                noble.replace("target", "update target"),
                unit.replace("update ", ""),
            ):
                with self.assertRaises(ValueError):
                    ci.validate([malformed, cmd, done], required, marks)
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

    def test_mixed(self):
        all_flags = cpu(0, ci.FEATURES)
        self.assertFalse(ci.missing_features(all_flags))
        for feature in ci.FEATURES:
            second = cpu(1, ci.FEATURES - {feature})
            self.assertEqual(ci.missing_features(all_flags + second), [feature])
        for missing in ("", "processor: 0\n", all_flags + "processor: 1", "flags: avx"):
            self.assertTrue(ci.missing_features(missing))

    def test_invariant(self):
        tiers = {
            "portable-proof": {"replay", "portable-objects"},
            "portable-kernels": {"oracle-scalar-regression"},
            "check": {"packed-isa"},
            "evidence": {"evidence-core"},
        }
        for missing in ([], ["bmi2"]):
            for name, target in (
                ("proofs", "portable-proof"),
                ("kernels", "portable-kernels"),
                ("evidence", "evidence"),
            ):
                args, required, _ = ci.plan(name, tiers, missing)
                self.assertIn(target, args)
                self.assertLessEqual(tiers[target], required)
                self.assertEqual("check" in args, name == "proofs" and not missing)
                self.assertEqual("packed-isa" in required, "check" in args)
                self.assertEqual("REPLAY_SHARD=rest" in args, name == "proofs")
        self.assertIn("-march=x86-64", " ".join(ci.plan("kernels", tiers, [])[0]))

    def test_sweeps(self):
        names = {f"{c}-native" for c in "abcdefg"}
        tiers = {"llvm-sweeps": names | {"proof"}}
        parts = [
            ci.plan("sweeps", tiers, [], f"{i}/3")[1] - {"doctor"} for i in (1, 2, 3)
        ]
        self.assertEqual(set().union(*parts), names)
        self.assertEqual(sum(map(len, parts)), len(names))
        for bad in ("0/3", "4/3", "1/8", "1", "a/b"):
            with self.assertRaises(ValueError):
                ci.plan("sweeps", tiers, [], bad)
        trace = "llvm/targets.mk:1: update target 'a-native' due to: target is .PHONY\n"
        good = (
            "a-native: 0 / 42,949,672,960 diffs (10 kernels x all 2^32, 20.64 s) PASS\n"
        )

        def check(*lines):
            with contextlib.redirect_stdout(io.StringIO()):
                ci.validate([trace, *lines], {"a-native"}, set(), {"a-native"})

        check(good)
        check(
            "as-if-acosh exhaustive 2^32 x 10 kernels (42.95B checks): errs=0 (13.93s)\n"
        )
        for bad in (
            [],
            [good, good],
            [good.replace(" 0 /", " 1 /")],
            [good.replace("PASS", "FAIL")],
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
        good = "replayed 145/867 modules of AsIf (shard 2/6, 0 failed)\n"
        with contextlib.redirect_stdout(io.StringIO()):
            ci.validate([*traces, good], required, marks)
            for bad_line in (
                "replayed 145/867 modules of AsIf (shard 1/6, 0 failed)\n",
                "replayed 145/867 modules of AsIf (shard 2/6, 1 failed)\n",
                "replayed 0/867 modules of AsIf (shard 2/6, 0 failed)\n",
            ):
                with self.assertRaises(ValueError):
                    ci.validate([*traces, bad_line], required, marks)

    def test_real(self):
        args, required, marks = ci.plan("real", {}, [])
        self.assertEqual(args, ["doctor", "proof-real"])
        lines = [
            *(
                f"Makefile:1: update target '{name}' due to: target is .PHONY\n"
                for name in sorted(required)
            ),
            "as-if: audited 97961 theorems\n",
            "as-if-real: audited 11890 theorems\n",
        ]
        with contextlib.redirect_stdout(io.StringIO()):
            ci.validate(lines, required, marks)
            for i in range(len(lines)):
                with self.assertRaises(ValueError):
                    ci.validate(lines[:i] + lines[i + 1 :], required, marks)
            with self.assertRaises(ValueError):
                ci.validate(
                    [*lines[:-1], "as-if-real: audited 0 theorems\n"], required, marks
                )

    def test_workflow_runs_every_part(self):
        root = Path(__file__).resolve().parents[1]
        text = (root / ".github/workflows/check.yml").read_text(encoding="utf-8")
        found = {}
        for job in re.split(r"(?m)^  (?=\w+:$)", text):
            if match := re.search(
                r"(\w+) --shard \"\$\{\{ matrix\.shard \}\}/(\d+)\"", job
            ):
                parts = re.search(r"(?m)^        shard: \[([\d, ]+)\]$", job)
                self.assertIsNotNone(parts, match[1])
                found[match[1]] = (parts[1], int(match[2]))
        self.assertEqual(set(found), {"replay", "sweeps"})
        for suite, (parts, total) in found.items():
            every = ", ".join(str(i) for i in range(1, total + 1))
            self.assertEqual(parts, every, suite)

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
            for marks in ({"complete"}, {"python3 -BO child": "0" * 64}):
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
        ]
        with contextlib.redirect_stdout(io.StringIO()):

            def verify(lines):
                ci.validate(lines, {"proof"}, {r"as-if: audited [1-9][0-9]* theorems"})

            verify(good)
            for bad in (
                [],
                good[1:],
                good[:-1],
                good * 2,
                [good[0], "as-if: audited 0 theorems\n"],
                good + ["fixed: skipped (requires AVX-512 F/DQ/BF16)"],
                good + ["skipping hardware residuals (FMA unavailable)"],
            ):
                with self.assertRaises(ValueError):
                    verify(bad)


class DiscoveryTests(unittest.TestCase):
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
