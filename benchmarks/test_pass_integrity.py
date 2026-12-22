"""Before this fix, wall("-100000.0000 (987.0%) NoOpFunctionPass") returned
100000.0 and --show accepted the original study in place of the hypot archive.
"""

import io
import unittest
from contextlib import redirect_stdout
from unittest.mock import Mock

import passes
from bfone_evidence import compiler as bfone_compiler
from quotient_evidence import compiler as quotient_compiler


class PassIntegrity(unittest.TestCase):
    def test_retained(self):
        self.assertEqual(set(passes.RETAINED), set(passes.STUDIES))
        for study, cases in passes.STUDIES.items():
            with self.subTest(study=study), redirect_stdout(io.StringIO()) as out:
                m = passes.archive(study)
                passes.show(m, retained=study)
                self.assertEqual(len(out.getvalue().splitlines()), len(cases))
                self.assertEqual(
                    {s.count("%") for _, _, s in m["pass_observations"]}, {3, 4}
                )

    def test_fixture_counts(self):
        # The one-lane BF16 rule removed a function after the archived study.
        m = passes.archive("bfone")
        fixtures = [m["inputs"][p + "-fixture"] for p in ("bfone", "bfpack")]
        fixtures[0].update(functions=37, sites=37)
        with self.assertRaisesRegex(ValueError, "fixtures"):
            passes.show(m)
        fixtures[1].update(functions=37, sites=37)
        with redirect_stdout(io.StringIO()):
            passes.show(m)
        with self.assertRaisesRegex(ValueError, "fixtures"):
            passes.show(m, retained="bfone")

    def test_swapped_studies(self):
        m = passes.archive("original")
        with self.assertRaisesRegex(ValueError, "study"):
            passes.show(m, retained="hypot_cbrt")

    def test_sequence(self):
        m = passes.archive("hypot_cbrt")
        rows = m["pass_observations"]
        for bad in (rows[:-1], rows + rows[:1], [rows[1], *rows[1:]]):
            with self.assertRaisesRegex(ValueError, "sequence"):
                passes.show(m | {"pass_observations": bad})

    def test_timing_fields(self):
        label = "NoOpFunctionPass"
        field = "0.0001 (  1.7%)   "
        line = field * 3 + label
        self.assertEqual(passes.wall(line, label), 0.0001)
        for bad in (
            "-100000.0000 (987.0%) " + label,
            "-" + line,
            "+" + line,
            line.replace("1.7%", "100.1%"),
            line.replace("1.7%", "1..7%"),
            field * 2 + label,
            field * 5 + label,
            line.replace(label, "Wrong" + label),
            line + " trailing",
            line.replace("0.0001", "9" * 320 + ".0001", 1),
        ):
            with self.subTest(line=bad), self.assertRaisesRegex(ValueError, "timings"):
                passes.wall(bad, label)

    def test_changed_column_count(self):
        # A missing or repeated field can still resemble a valid LLVM row.
        for count in (3, 4):
            m = passes.archive("original")
            row = next(r for r in m["pass_observations"] if r[2].count("%") == count)
            first, rest = row[2].split("%)", 1)
            row[2] = rest.strip() if count == 4 else first + "%)   " + row[2]
            with (
                self.subTest(count=count),
                self.assertRaisesRegex(ValueError, "manifest"),
            ):
                passes.show(m, retained="original")

    def test_wrong_pass(self):
        m = passes.archive("original")
        row = next(r for r in m["pass_observations"] if r[:2] == ["odd-stock", "pass"])
        row[2] = row[2].replace("asif::OddPass", "other::OddPass")
        with self.assertRaisesRegex(ValueError, "timings"):
            passes.show(m)

    def test_compiler_and_fixtures(self):
        m = passes.archive("hypot_cbrt")
        for change in ({"libraries": {}}, {"opt": "unknown"}):
            with self.assertRaisesRegex(ValueError, "compiler"):
                passes.show(m | change)
        for key in ("source", "bitcode", "transformed"):
            info = next(iter(m["inputs"].values()))
            original = info.pop(key)
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "fixtures"):
                passes.show(m)
            info[key] = original

    def test_retained_metadata(self):
        for key in ("source", "bitcode", "transformed"):
            m = passes.archive("original")
            m["inputs"]["roots"][key] = "f" * 64
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "manifest"):
                passes.show(m, retained="original")
        m = passes.archive("original")
        for change in ({"revision": "0" * 40}, {"opt": "LLVM version 99.0.0"}):
            with self.assertRaisesRegex(ValueError, "manifest"):
                passes.show(m | change, retained="original")
        m["libraries"]["build/AsIf.so"]["sha256"] = "a" * 64
        with self.assertRaisesRegex(ValueError, "manifest"):
            passes.show(m, retained="original")

    def test_well_formed_replacement(self):
        # Fresh results can differ. A single plausible wall time in a pinned
        # archive must be caught even if it leaves the median unchanged.
        for study in passes.STUDIES:
            m = passes.archive(study)
            row = m["pass_observations"][0]
            prefix, _, label = row[2].rsplit("%)", 2)
            row[2] = prefix + "%)   0.1234 ( 40.0%)" + label
            with self.subTest(study=study), redirect_stdout(io.StringIO()):
                passes.show(m)
                with self.assertRaisesRegex(ValueError, "manifest"):
                    passes.show(m, retained=study)
                if study in ("bfone", "quotient"):
                    compiler = bfone_compiler if study == "bfone" else quotient_compiler
                    with self.assertRaisesRegex(ValueError, "manifest"):
                        compiler(m)

    def test_duplicate_json_field(self):
        path = Mock(suffix=".json")
        path.read_bytes.return_value = b'{"inputs":{"source":"wrong","source":"right"}}'
        with self.assertRaisesRegex(ValueError, "duplicate"):
            passes.read_manifest(path)
