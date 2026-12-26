"""Run the actual register check in the unit tier, then attack it in isolation."""

import contextlib
import hashlib
import io
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

with patch.object(sys, "path", [str(Path(__file__).resolve().parents[1]), *sys.path]):
    from tools import claims, evidence_readers


class Review(unittest.TestCase):
    def test_repository(self):
        claims.verify()

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for folder in ("docs", "tools", "benchmarks", "real"):
            (self.root / folder).mkdir()
        for name in claims.POLICY:
            (self.root / name).write_text("Shared assumptions\n")
        (self.root / "benchmarks/archives.py").write_text('print("archives")\n')
        self.manifest = self.root / evidence_readers.MANIFEST
        self.manifest.write_text(
            hashlib.sha256(b"archives\n").hexdigest()
            + "  "
            + evidence_readers.ARCHIVES
            + "\n"
        )
        self.register = self.root / claims.REGISTER
        self.coverage = self.root / claims.COVERAGE
        self.record = self.root / "record.json"
        self.record.write_text("[]")
        self.register.write_text(
            r"| CLM-001 | Compare \|x\| | Sampled | CPU | [run](../record.json) | read |"
            + "\n"
        )
        self.coverage.write_text(
            "## Review by claim\n"
            "| 001 | None | Sample | None | Sign bit | Change one result. |\n"
        )
        self.index = self.root / claims.INVENTORY
        self.save_review()
        self.assertEqual(claims.verify(self.root), 1)

    def save_review(self):
        self.index.write_text(
            "".join(
                f"{digest} {key}\n"
                for key, digest in claims.inventory(self.root).items()
            )
        )

    def add_reader(self):
        command = "python3 -BO benchmarks/check.py --offline"
        reader = self.root / "benchmarks/check.py"
        reader.write_text("import sys\nprint(sys.argv[1])\n")
        self.manifest.write_text(
            self.manifest.read_text()
            + hashlib.sha256(b"--offline\n").hexdigest()
            + f"  {command}  CLM-001\n"
        )
        return reader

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

    def test_shadow_profile(self):
        original = self.coverage.read_text()
        for section in ("## Notes", "## Pages outside the register"):
            self.coverage.write_text(
                original
                + section
                + "\n| 001 | Bytes | Exhaustive | Measured | All | None |\n"
            )
            with self.assertRaisesRegex(ValueError, "outside review table"):
                claims.inventory(self.root)

    def test_negative_status(self):
        for label in ("Not exhaustive", "No exhaustive sweep", "Non-exhaustive test"):
            with self.assertRaisesRegex(ValueError, "domain"):
                claims.check_scope(
                    "CLM-001", "A sample", label, "None", "Exhaustive", "None"
                )

    def test_mixed_domain(self):
        for domain in ("2³²", "2^32"):
            report = f"Samples for all functions and all {domain} inputs for a subset"
            claims.check_scope("CLM-120h", report, "Sampled", "None", "Mixed", "None")
        with self.assertRaises(ValueError):
            claims.check_scope(
                "CLM-120h", "All 2³² inputs", "Exhaustive", "None", "Mixed", "None"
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

    def test_proof_and_timing_require_evidence(self):
        with self.assertRaisesRegex(ValueError, "missing proof"):
            claims.check_scope(
                "CLM-001", "An algorithm", "Proved", "None", "Sample", "None"
            )
        for label in ("Measured", "Sampled and measured"):
            with self.assertRaisesRegex(ValueError, "measurement"):
                claims.check_scope(
                    "CLM-006b", "Faster", label, "None", "Sample", "None"
                )
        self.coverage.write_text(self.coverage.read_text().replace("None", "Model", 1))
        with self.assertRaisesRegex(ValueError, "Lean model"):
            claims.inventory(self.root)

    def test_shared_assumptions(self):
        findings = claims.load(self.root)
        for name in claims.POLICY:
            self.assertIn("POLICY", claims.affected(findings, name, self.root))
            path = self.root / name
            original = path.read_text()
            for default in ("abrupt underflow", "candidate time over baseline time"):
                path.write_text(default + "\n" + original)
                self.assertEqual(findings, claims.load(self.root))
                with (
                    self.subTest(name=name, default=default),
                    self.assertRaisesRegex(ValueError, "POLICY"),
                ):
                    claims.verify(self.root)
            path.write_text(original)
        self.register.write_text(self.register.read_text().replace("CPU", "GPU"))
        with self.assertRaisesRegex(ValueError, "for CLM-001$"):
            claims.verify(self.root)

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
        study = self.root / "docs/new-study.md"
        study.write_text("# Results\n")
        for intro in ("", "See the [note](new-study.md).\n"):
            self.coverage.write_text(intro + self.coverage.read_text())
            with self.assertRaisesRegex(ValueError, "new-study"):
                claims.inventory(self.root)
        with self.coverage.open("a") as out:
            out.write("\n## Pages outside the register\n")
            out.write("| [Note](new-study.md) | No replayable evidence. |\n")
        self.assertEqual(len(claims.load(self.root)), 1)
        with self.assertRaisesRegex(ValueError, "POLICY"):
            claims.verify(self.root)

    def test_import_paths(self):
        # The real library imports a base model through both a long and a
        # short chain. A similarly named file is unrelated.
        for name, body in {
            "AsIf.lean": "import AsIf.A\n",
            "AsIf/A.lean": "import AsIf.B\n",
            "AsIf/B.lean": "import  AsIf.C\n",
            "AsIf/C.lean": "def x := 1\n",
            "AsIf/CA.lean": "def y := 1\n",
            "real/AsIfReal.lean": "import AsIfReal.Link\n",
            "real/AsIfReal/Link.lean": "import AsIf.A\nimport AsIf.B\n",
            "tests/Check.lean": "import AsIfReal.Link\n",
        }.items():
            file = self.root / name
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(body)
        self.register.write_text(
            self.register.read_text().replace("record.json", "tests/Check.lean")
        )
        findings = claims.load(self.root)
        chain = tuple(
            map(
                Path,
                (
                    "tests/Check.lean",
                    "real/AsIfReal/Link.lean",
                    "AsIf/B.lean",
                    "AsIf/C.lean",
                ),
            )
        )
        for target, route in {
            "AsIf/C.lean": chain,
            "AsIf/B.lean": chain[:-1],
            "AsIf": (*chain[:2], Path("AsIf/A.lean")),
            "real": chain[:2],
            "tests/Check.lean": (),
        }.items():
            expected = [("CLM-001", route)]
            if target == "real":
                # The subproject has its own toolchain and package pins.
                expected.insert(0, ("POLICY", ()))
            self.assertEqual(list(claims.impact(findings, target, self.root)), expected)
        self.assertFalse(claims.affected(findings, "AsIf/C.lean", self.root))
        self.assertFalse(list(claims.impact(findings, "AsIf/CA.lean", self.root)))
        with self.assertRaises(ValueError):
            list(claims.impact(findings, "..", self.root))
        self.save_review()
        (self.root / "AsIf/CA.lean").write_text("def y := 2\n")
        self.assertEqual(claims.verify(self.root), 1)
        (self.root / "AsIf/C.lean").write_text("def x := 2\n")
        with self.assertRaisesRegex(ValueError, "for CLM-001$"):
            claims.verify(self.root)

    def test_native_include_paths(self):
        # Include a cycle, an ambiguous header staged without its parent
        # directory, a closer header and a possible external file. Nothing
        # is compiled, even in a source with a preprocessor error.
        for name, body in {
            "tests/cuda/panel.cu": (
                '#error do not compile\n#include "../shared.h"\n'
                '#include "local.h"\n#import "ext/staged.cuh"\n'
                '#include "../../build/ext/staged.cuh"\n#include "../../.local/tmp.h"\n'
                '#include <foreign.h>\n#include "../../../external.h"\n'
            ),
            "tests/shared.h": ' # include "cuda/panel.cu"\n#include "core/entry.inc"\n',
            "core/entry.inc": '#if 0\n#include "op.h"\n#endif\n',
            "core/op.h": "",
            "tests/cuda/local.h": "",
            "kernels/local.h": "",
            "kernels/ext/staged.cuh": '.include "leaf.S"\n',
            "kernels/ext/leaf.S": "",
            "tests/ext/staged.cuh": "",
            "build/ext/staged.cuh": "",
            ".local/tmp.h": "",
            "other/staged.cuh": "",
            "foreign.h": "",
        }.items():
            file = self.root / name
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(body)
        self.register.write_text(
            self.register.read_text().replace("record.json", "tests/cuda/panel.cu")
        )
        findings = claims.load(self.root)
        for tail in (
            ("tests/shared.h", "core/entry.inc", "core/op.h"),
            ("tests/cuda/local.h",),
            ("tests/ext/staged.cuh",),
            ("kernels/ext/staged.cuh", "kernels/ext/leaf.S"),
        ):
            target = tail[-1]
            with self.subTest(path=target):
                self.assertEqual(
                    list(claims.impact(findings, target, self.root)),
                    [("CLM-001", tuple(map(Path, ("tests/cuda/panel.cu", *tail))))],
                )
        for path in ("foreign.h", "other", "kernels/local.h", "build", ".local"):
            self.assertFalse(list(claims.impact(findings, path, self.root)))
        self.assertFalse(claims.affected(findings, "core/op.h", self.root))
        self.save_review()
        (self.root / "build/ext/staged.cuh").write_text("#error stale\n")
        self.assertEqual(claims.verify(self.root), 1)
        # Introducing a nearer header hides both suffix matches. All three
        # can have identical bytes and the set of paths must still change.
        local = self.root / "tests/cuda/ext/staged.cuh"
        local.parent.mkdir()
        local.write_bytes((self.root / "tests/ext/staged.cuh").read_bytes())
        with self.assertRaisesRegex(ValueError, "for CLM-001$"):
            claims.verify(self.root)
        local.unlink()
        (self.root / "kernels/ext/leaf.S").write_text(".byte 1\n")
        with self.assertRaisesRegex(ValueError, "for CLM-001$"):
            claims.verify(self.root)

    def test_python_import_paths(self):
        # A reader reaches helpers by script-local name and by package
        # path. Static analysis must neither execute them nor loop on cycles.
        reader = self.add_reader()
        reader.write_text(
            "import costs as prices\n"
            "if False:\n    from tests.case import check\n"
            "raise RuntimeError('the reader must not run')\n"
        )
        for name, body in {
            "benchmarks/costs.py": "from tests.case.check import estimate\n",
            "tests/case/check.py": "from . import helper\n",
            "tests/case/helper.py": "import tests.case.check\nfrom ..data import score\n",
            "tests/data/score.py": "def f(): pass\n",
            "tests/data/__init__.py": "",
            "tests/data/scores.py": "raise RuntimeError('unrelated')\n",
            "tests/costs.py": "unrelated",
        }.items():
            file = self.root / name
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(body)
        findings = claims.load(self.root)

        def routes(target):
            return list(claims.impact(findings, target, self.root))

        chain = tuple(
            map(
                Path,
                (
                    "benchmarks/check.py",
                    "tests/case/check.py",
                    "tests/case/helper.py",
                    "tests/data/score.py",
                ),
            )
        )
        for target, expected in {
            "benchmarks/costs.py": (chain[0], Path("benchmarks/costs.py")),
            "tests/case": chain[:2],
            "tests/case/helper.py": chain[:3],
            "tests/data/score.py": chain,
            "tests/data/__init__.py": (*chain[:3], Path("tests/data/__init__.py")),
        }.items():
            self.assertEqual(routes(target), [("CLM-001", expected)])
        self.assertFalse(routes("tests/data/scores.py"))
        self.assertFalse(routes("tests/costs.py"))
        self.assertFalse(claims.affected(findings, "tests/case/helper.py", self.root))
        hashes = dict(claims.file_hashes(findings, self.root))["CLM-001"]
        self.assertEqual(list(hashes), sorted(hashes))
        self.assertEqual(
            set(hashes),
            {
                *chain,
                Path("benchmarks/costs.py"),
                Path("tests/data/__init__.py"),
                Path("record.json"),
            },
        )
        for path, digest in hashes.items():
            self.assertEqual(
                hashlib.sha256((self.root / path).read_bytes()).digest(), digest
            )
        self.save_review()
        (self.root / "tests/data/score.py").unlink()
        with self.assertRaisesRegex(ValueError, "for CLM-001$"):
            claims.verify(self.root)
        reader.write_text("from . import\n")
        with self.assertRaisesRegex(ValueError, "cannot index imports"):
            routes("tests/data")
        with self.assertRaisesRegex(ValueError, "cannot index imports"):
            claims.verify(self.root)

    def test_scoped_search_paths(self):
        self.add_reader().write_text(
            "import tests.kernels.check\nfrom tests.other import unrelated\n"
        )
        for name, body in {
            "tests/kernels/check.py": "from ci_receipts import expected\nfrom . import local\n",
            "tools/ci_receipts.py": "raise RuntimeError('do not run')\n",
            "tools/local.py": "",
            "tools/scoped.py": "",
            "tests/other/unrelated.py": "import scoped\n",
            "unrelated/ci_receipts.py": "",
            "build/ci_receipts.py": "",
        }.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(body)
        findings = claims.load(self.root)
        result = dict(claims.file_hashes(findings, self.root))["CLM-001"]
        self.assertEqual(
            set(result),
            set(
                map(
                    Path,
                    (
                        "benchmarks/check.py",
                        "record.json",
                        "tests/kernels/check.py",
                        "tests/other/unrelated.py",
                        "tools/ci_receipts.py",
                    ),
                )
            ),
        )
        self.save_review()
        (self.root / "tools/ci_receipts.py").write_text("expected = 'stale'\n")
        with self.assertRaisesRegex(ValueError, "for CLM-001$"):
            claims.verify(self.root)

    def test_leaf_contract_inputs(self):
        table = Path("tools/leaf-contracts.txt")
        source = Path("kernels/x86_64/leaf.S")
        proof = Path("AsIf/X86/Leaf.lean")
        model = Path("AsIf/X86/Model.lean")
        self.register.write_text(
            self.register.read_text().replace("record.json", str(table))
        )
        for name, body in {
            table: f"as_if_leaf {'a' * 64} {source} AsIf.X86.Leaf AsIf.X86.Leaf.correct\n",
            source: "ret\n",
            proof: "import AsIf.X86.Model\n",
            model: "def step := 0\n",
        }.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(body)
        findings = claims.load(self.root)
        self.assertEqual(
            set(dict(claims.file_hashes(findings, self.root))["CLM-001"]),
            {table, source, proof, model},
        )
        for item, route in ((source, (table, source)), (model, (table, proof, model))):
            self.assertEqual(
                list(claims.impact(findings, str(item), self.root)),
                [("CLM-001", route)],
            )
            self.save_review()
            with (self.root / item).open("a") as out:
                out.write("\n")
            with self.assertRaisesRegex(ValueError, "for CLM-001$"):
                claims.verify(self.root)

    def test_changed_reader_dependency(self):
        # An unchanged command can read a different rounding rule and
        # still print the expected summary for the retained measurements.
        reader = self.add_reader()
        helper = reader.with_name("rounding.py")
        helper.write_text("def nearest(x): return round(x)\n")
        reader.write_text("import rounding\n" + reader.read_text())
        with self.register.open("a") as out:
            out.write(
                "| CLM-002 | Other | Sampled | CPU | [run](../record.json) | read |\n"
            )
        with self.coverage.open("a") as out:
            out.write("| 002 | None | Sample | None | Word | Change a bit. |\n")
        self.save_review()
        helper.write_text("def nearest(x): return int(x + 0.5)\n")
        with (
            patch("subprocess.run") as run,
            self.assertRaisesRegex(ValueError, "for CLM-001$"),
        ):
            claims.replay("CLM-001", self.root)
        run.assert_not_called()

    def test_one_observation_per_id(self):
        original = self.coverage.read_text()
        for old, new in (
            ("Sign bit", ""),
            ("Sign bit | ", ""),
            ("001 |", "001, 002 |"),
            ("001 |", "001A |"),
            ("Change one result.", ""),
        ):
            self.coverage.write_text(original.replace(old, new))
            with self.subTest(new=new), self.assertRaises(ValueError):
                claims.inventory(self.root)

    def test_direct_artifacts(self):
        original = self.register.read_text()
        for evidence in (
            "[write-up](claim-coverage.md)",
            "[folder](../tools)",
            "[website](https://example.org/publication)",
            "`[not a link](../record.json)`",
            "[traversal](../../outside.json)",
            "](../record.json)",
            "[](../record.json)",
            "![picture](../record.json)",
            "<!-- [hidden](../record.json) -->",
            r"\[escaped](../record.json)",
            "``[hidden](../record.json)``",
        ):
            self.register.write_text(
                original.replace("[run](../record.json)", evidence)
            )
            with self.subTest(evidence=evidence), self.assertRaises(ValueError):
                claims.inventory(self.root)

    def test_evidence_cell(self):
        self.coverage.write_text(
            self.coverage.read_text().replace("Sign bit", "[Example](../record.json)")
        )
        self.register.write_text(
            self.register.read_text().replace("[run](../record.json)", "See example")
        )
        with self.assertRaisesRegex(ValueError, "direct artifact"):
            claims.inventory(self.root)

    def test_measured_needs_record(self):
        self.coverage.write_text(
            self.coverage.read_text().replace("Sample | None", "Sample | Measured")
        )
        original = self.register.read_text().replace("Sampled", "Measured")
        for source in ("model.lean", "timer.c"):
            (self.root / source).write_text("code")
            self.register.write_text(original.replace("record.json", source))
            with self.assertRaisesRegex(ValueError, "measurement record"):
                claims.inventory(self.root)
        self.register.write_text(original)
        with self.assertRaisesRegex(ValueError, "offline reader"):
            claims.inventory(self.root)
        self.add_reader()
        claims.inventory(self.root)

    def test_offline_replay(self):
        with self.assertRaisesRegex(ValueError, "unknown claim"):
            claims.replay("CLM-002", self.root)
        with self.assertRaisesRegex(ValueError, "no offline replay"):
            claims.replay("CLM-001", self.root)
        reader = self.add_reader()
        with self.assertRaisesRegex(ValueError, "review statement"):
            claims.replay("CLM-001", self.root)
        self.save_review()
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            claims.replay("CLM-001", self.root)
        self.assertIn(
            "archives\n$ python3 -BO benchmarks/check.py --offline\n--offline\n",
            out.getvalue(),
        )
        findings = claims.load(self.root)
        self.assertEqual(claims.affected(findings, reader, self.root), ["CLM-001"])
        self.assertEqual(
            claims.affected(findings, self.manifest, self.root), ["POLICY", "CLM-001"]
        )

    def test_archive_check_has_one_owner(self):
        self.add_reader()
        self.save_review()
        before = claims.inventory(self.root)
        # An unrelated addition changes the archive receipt, but leaves
        # the replay command, code and evidence for CLM-001 intact.
        for path in (
            self.root / "benchmarks/archives.py",
            self.root / "benchmarks/archives.sha256",
            self.manifest,
            self.record,
        ):
            original = path.read_text()
            if path == self.manifest:
                changed = "0" * 64 + original[64:]
            else:
                changed = original + "\n"
            path.write_text(changed)
            with self.subTest(path=path):
                keys = {"CLM-001" if path == self.record else "POLICY"}
                after = claims.inventory(self.root)
                self.assertEqual({k for k in before if before[k] != after[k]}, keys)
                with (
                    patch("subprocess.run") as run,
                    self.assertRaisesRegex(ValueError, next(iter(keys))),
                ):
                    claims.replay("CLM-001", self.root)
                run.assert_not_called()
            path.write_text(original)

    def test_replay_checks_before_running(self):
        reader = self.add_reader()
        self.save_review()
        for path in (self.record, reader, self.manifest):
            content = path.read_text()
            path.write_text(
                content.replace("--offline", "--again")
                if path == self.manifest
                else content + "\n"
            )
            with (
                self.subTest(file=path),
                patch("subprocess.run") as run,
                self.assertRaisesRegex(ValueError, "review statement"),
            ):
                claims.replay("CLM-001", self.root)
            run.assert_not_called()
            path.write_text(content)

    def test_offline_receipts(self):
        reader = self.add_reader()
        for source, error in (
            ('print("--offline", end="")', "changed reader output"),
            ('print("--offline")\nprint("additional")', "changed reader output"),
            ('print("--offline")\nraise SystemExit(2)', "exited 2"),
        ):
            reader.write_text(source)
            self.save_review()
            with (
                self.subTest(source=source),
                contextlib.redirect_stdout(io.StringIO()),
                self.assertRaisesRegex(ValueError, error),
            ):
                claims.replay("CLM-001", self.root)

    def test_manifest(self):
        script = self.add_reader()
        original = self.manifest.read_text()
        prefix, last = original.splitlines(keepends=True)
        for invalid in (
            last,
            original + last,
            original.replace("CLM-001", "CLM-002"),
            original.replace("CLM-001", "CLM-001 CLM-001"),
            original.replace("CLM-001", "CLM-1"),
            original.replace("--offline", "--offline; echo fake"),
            original.replace("check.py", "../tools/claims.py"),
            original.replace("check.py", "absent.py"),
            original.replace("python3 -BO benchmarks/check.py", "python3 -B -c"),
            prefix + "!" + last,
        ):
            self.manifest.write_text(invalid)
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                claims.load(self.root)
        self.manifest.write_text(original)
        script.unlink()
        script.symlink_to("archives.py")
        with self.assertRaisesRegex(ValueError, "indirect reader"):
            claims.load(self.root)

    def test_challenge_and_limits_are_tracked(self):
        source = self.root / "tools/control.py"
        source.write_text("value = 0\n")
        limit = self.root / "docs/scope.md"
        limit.write_text("# Signed zeros\n")
        self.coverage.write_text(
            self.coverage.read_text().replace(
                "Change one result.", "Change the [control](../tools/control.py)."
            )
        )
        self.register.write_text(
            self.register.read_text().replace(
                "CPU", "See [exceptions](scope.md#signed-zeros)."
            )
        )
        first = claims.inventory(self.root)
        source.write_text("value = 1\n")
        second = claims.inventory(self.root)
        self.assertNotEqual(first, second)
        limit.write_text("# Signed zeros\nBoth signs.\n")
        self.assertNotEqual(second, claims.inventory(self.root))
        findings = claims.load(self.root)
        self.assertEqual(
            claims.affected(findings, "tools", self.root), ["POLICY", "CLM-001"]
        )
        for name in ("tools/control.py", "record.json", "docs/scope.md"):
            self.assertEqual(claims.affected(findings, name, self.root), ["CLM-001"])
        self.assertEqual(claims.affected(findings, "tool", self.root), [])
        detail = claims.describe("CLM-001", findings["CLM-001"])
        for needle in ("Sign bit", "exceptions", "tools/control.py", "record.json"):
            self.assertIn(needle, detail)
        limit.write_text("# Changed heading\n")
        with self.assertRaisesRegex(ValueError, "no such heading"):
            claims.inventory(self.root)
